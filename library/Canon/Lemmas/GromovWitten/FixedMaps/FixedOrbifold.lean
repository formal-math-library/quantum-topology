/-
Integration over the space of fixed maps.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Orbifold
import Canon.Lemmas.GromovWitten.FixedMaps.Decomposition
import Canon.Lemmas.GromovWitten.FixedMaps.GluingData
import Canon.Lemmas.GromovWitten.FixedMaps.GraphCount
import Canon.Lemmas.GromovWitten.FixedMaps.GraphIntegral

/-!
# Integration over the space of fixed maps

The space of fixed maps is compact, and its components are complex orbifolds.  A map with `a`
automorphisms has the weight `a`, so that it counts `1 / a`.

## Main definitions

* `GromovWitten.FixedMaps.FixedSpace.automorphismCount`: the weights.
* `GromovWitten.FixedMaps.FixedSpace.integral`: integration over the space of fixed maps.

## Main results

* `GromovWitten.FixedMaps.NumberedGraph.existsUnique_isGluedIntegral`: the integral is unique.
* `GromovWitten.FixedMaps.FixedSpace.isOrbifoldIntegral_integral`: it is the integral of an
  orbifold.
* `GromovWitten.FixedMaps.FixedSpace.integral_eq_finsum_numberedGraph`: the integral as a sum over
  the numbered graphs.
-/

open Function Set StableMappingClass.Moduli GromovWitten.TorusKnotBrane
open scoped Nat

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

attribute [local instance] StableMappingClass.Moduli.t2Space
  StableMappingClass.Moduli.compactSpace_moduli

variable {g h n d : ℕ}

/-- Isomorphic stable maps have equally many automorphisms. -/
theorem StableMap.card_automorphisms_eq {f f' : StableMap g n d} (hf : f.toModuli = f'.toModuli) :
    Nat.card f.automorphisms = Nat.card f'.automorphisms := by
  obtain ⟨e, he⟩ := toModuli_eq_iff.1 hf
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv.permCongr fun σ => ⟨?_, ?_⟩)
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, he.symm.trans (ha.trans he), rfl⟩
  · rintro ⟨a, ha, hσ⟩
    refine ⟨_, he.trans (ha.trans he.symm), ?_⟩
    ext x
    simp [biholTrans, biholSymm, hσ, Equiv.permCongr_apply]

/-- The curves at the vertices of a numbered graph are stable. -/
theorem NumberedGraph.two_lt (Γ : NumberedGraph g h n d) (v : Fin Γ.a ⊕ Fin Γ.b) :
    2 < 2 * (Γ.graph.genus v : ℕ) + numPoints Γ.graph Γ.mark v := by
  unfold numPoints
  split_ifs with hv
  · omega
  · rw [IsPoint] at hv
    omega

/-- **Every fixed map is glued** from the curves at the vertices of a numbered graph. -/
theorem exists_glue_eq (x : FixedSpace g h n d) :
    ∃ (Γ : NumberedGraph g h n d) (y : Γ.Space), Γ.glue y = x := by
  obtain ⟨f, hx, hf⟩ := x.2
  obtain ⟨Γ, m, C, i, j, hA, -⟩ := exists_isAssembly_hasNumbering (hx ▸ x.1.2) hf
    ((Finite.equivFin _).symm, (Finite.equivFin _).symm, (Finite.equivFin _).symm)
  have hpt := fun v => hA.exists_slotVertex_eq (v := v)
  exact ⟨⟨Γ, m, hpt⟩, fun v => .mk (C v),
    Subtype.ext (Subtype.ext ((glueMap_mk hpt hA).trans hx))⟩

instance : T2Space (FixedSpace g h n d) := by
  choose S hS h using NumberedGraph.exists_finite_glue_eq_iff (g := g) (h := h) (n := n) (d := d)
  exact t2Space_of_finite_homeomorph (fun _ => isOpen_fixedSpace_iff) exists_glue_eq h hS

instance : CompactSpace (FixedSpace g h n d) := by
  refine ⟨?_⟩
  rw [← iUnion_eq_univ_iff.2 fun x => (exists_glue_eq x)]
  exact isCompact_iUnion fun Γ => isCompact_range Γ.continuous_glue

instance (Γ : NumberedGraph g h n d) : ConnectedSpace Γ.Space :=
  have := fun v => StableMappingClass.Recon.connectedSpace_moduli (Γ.two_lt v)
  inferInstance

instance : Finite (ConnectedComponents (FixedSpace g h n d)) := by
  refine .of_surjective (fun Γ : NumberedGraph g h n d => .mk (Γ.glue (Classical.arbitrary _)))
    fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨Γ, y, rfl⟩ := exists_glue_eq x
  exact ⟨Γ, ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range Γ.continuous_glue
    ).subset_connectedComponent ⟨y, rfl⟩ ⟨_, rfl⟩)⟩

/-- The **number of automorphisms** of a fixed map. -/
def FixedSpace.automorphismCount (x : FixedSpace g h n d) : ℕ :=
  Nat.card x.2.choose.automorphisms

theorem FixedSpace.automorphismCount_eq {x : FixedSpace g h n d} {f : StableMap g (h + n) d}
    (hf : f.toModuli = x.1) : x.automorphismCount = Nat.card f.automorphisms :=
  StableMap.card_automorphisms_eq (x.2.choose_spec.1.trans hf.symm)

/-- New numbers permute and relabel the curves at the vertices. -/
theorem IsRenumbering.isRelabelling {a b e : ℕ} {Γ Γ' : FixedGraph g d h a b e}
    {m m' : Fin n → Fin a ⊕ Fin b} {ρ : Renumbering a b e} (hρ : IsRenumbering ρ Γ m Γ' m') :
    CurveGraph.IsRelabelling hρ.homeomorph :=
  ⟨ρ.vertex, fun v => congrArg Fin.val (hρ.genus v).symm, hρ.label, hρ.homeomorph_apply⟩

namespace NumberedGraph

variable (Γ : NumberedGraph g h n d)

/-- The automorphisms of a glued map are those of the graph that keep the curves, those of the
curves, and the deck transformations of the covers. -/
theorem automorphismCount_glue
    (C : ∀ v, StableNodalCurve (Γ.graph.genus v) (numPoints Γ.graph Γ.mark v)) :
    (Γ.glue fun v => .mk (C v)).automorphismCount =
      Nat.card (MulAction.stabilizer Γ.automorphisms (fun v => .mk (C v) : Γ.Space)) *
        ((∏ k, (Γ.graph.degree k : ℕ)) *
          ∏ v, Nat.card (StableMappingClass.Moduli.automorphisms (C v))) := by
  obtain ⟨f, i, j, hA⟩ := exists_isAssembly (N := numPoints Γ.graph Γ.mark)
    (fun _ hv => (if_neg hv).symm) Γ.exists_slot C
  rw [FixedSpace.automorphismCount_eq (glueMap_mk Γ.exists_slot hA).symm, hA.card_automorphisms,
    mul_comm (∏ k, _)]
  congr 1
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeExists (· ∈ Γ.automorphisms)
    fun ρ : Γ.automorphisms => ρ • (fun v => .mk (C v) : Γ.Space) = fun v => .mk (C v)).symm

/-- **Integration over the space of fixed maps** exists and is unique: the space is glued from the
products of the moduli spaces of the curves at the vertices of the numbered graphs. -/
theorem existsUnique_isGluedIntegral : ∃! J : ComplexCohomology (FixedSpace g h n d) →ₗ[ℂ] ℂ,
    IsGluedIntegral (fun Γ : NumberedGraph g h n d => CurveGraph.familyChart finSumFinEquiv.symm
        (fun v => Γ.graph.genus v) (numPoints Γ.graph Γ.mark))
      (fun Γ => ⟨Γ.glue, Γ.continuous_glue⟩) FixedSpace.automorphismCount J := by
  refine CurveGraph.existsUnique_isGluedIntegral (fun Γ => finSumFinEquiv.symm) two_lt
    isOpenMap_glue exists_glue_eq (G := fun Γ => Γ.automorphisms) (fun Γ x y => glue_eq_iff)
    (fun Γ => Finset.prod_ne_zero_iff.2 fun k _ => (Γ.graph.degree_pos k).ne')
    automorphismCount_glue (fun Γ ρ => ρ.2.isRelabelling) fun Γ Γ' x y hxy => ?_
  obtain ⟨ρ, rfl⟩ := mem_range_renumber_iff.2 ⟨y, hxy.symm⟩
  exact ⟨_, (Γ.isRenumbering_renumber ρ).isRelabelling, glue_renumber ρ⟩

end NumberedGraph

namespace FixedSpace

/-- **Integration over the space of fixed maps.**  Its components are complex orbifolds in which a
map with `a` automorphisms has the weight `a`, so that it counts `1 / a`. -/
def integral : ComplexCohomology (FixedSpace g h n d) →ₗ[ℂ] ℂ :=
  NumberedGraph.existsUnique_isGluedIntegral.choose

/-- The integral is that of an orbifold in which the weights are the numbers of automorphisms. -/
theorem isOrbifoldIntegral_integral :
    IsOrbifoldIntegral automorphismCount
      (integral : ComplexCohomology (FixedSpace g h n d) →ₗ[ℂ] ℂ) :=
  NumberedGraph.existsUnique_isGluedIntegral.choose_spec.1.isOrbifoldIntegral

/-- **The integral over the space of fixed maps is a sum over the numbered graphs.** -/
theorem integral_eq_finsum_numberedGraph (x : ComplexCohomology (FixedSpace g h n d)) :
    integral x = ∑ᶠ Γ : NumberedGraph g h n d, (∏ k, (Γ.graph.degree k : ℂ))⁻¹ *
      graphIntegral (fun v => Γ.graph.genus v) (numPoints Γ.graph Γ.mark)
        (ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ x) / (Γ.a ! * Γ.b ! * Γ.e !) := by
  refine (CurveGraph.isGluedIntegral_apply_eq _ NumberedGraph.two_lt NumberedGraph.isOpenMap_glue
    exists_glue_eq (G := fun Γ => Γ.automorphisms) (fun Γ x y => NumberedGraph.glue_eq_iff)
    (fun Γ => Finset.prod_ne_zero_iff.2 fun k _ => (Γ.graph.degree_pos k).ne')
    NumberedGraph.automorphismCount_glue NumberedGraph.existsUnique_isGluedIntegral.choose_spec.1
    x).trans (finsum_congr fun Γ => ?_)
  have h : (Γ.a ! * Γ.b ! * Γ.e ! : ℂ) =
      Nat.card {Γ' : NumberedGraph g h n d // ∃ x y, Γ.glue x = Γ'.glue y} *
        Nat.card Γ.automorphisms := by
    norm_cast
    rw [← NumberedGraph.card_range_renumber]
    exact congrArg (· * _) (Nat.card_congr (Equiv.subtypeEquivRight fun Γ' =>
      ⟨fun hΓ' => ⟨Classical.arbitrary _, (NumberedGraph.mem_range_renumber_iff.1 hΓ').imp
        fun _ => Eq.symm⟩, fun ⟨x, y, hxy⟩ => NumberedGraph.mem_range_renumber_iff.2
          ⟨y, hxy.symm⟩⟩))
  rw [h, div_eq_inv_mul, ← mul_assoc, ← mul_inv, Nat.cast_prod]
  rfl

open scoped Classical in
/-- The integral as a sum over the graphs of the fixed maps and over the vertices of the marked
points. -/
theorem integral_eq_sumFixedGraph (x : ComplexCohomology (FixedSpace g h n d)) :
    integral x = sumFixedGraph g d h fun {a b _} Γ => ∑ m : Fin n → Fin a ⊕ Fin b,
      if hm : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v then
        (∏ k, (Γ.degree k : ℂ))⁻¹ * graphIntegral (fun v => Γ.genus v) (numPoints Γ m)
          (ComplexCohomology.pullback ⟨NumberedGraph.glue ⟨Γ, m, hm⟩,
            NumberedGraph.continuous_glue _⟩ x)
      else 0 :=
  (integral_eq_finsum_numberedGraph x).trans (finsum_numberedGraph _)

end FixedSpace

end GromovWitten.FixedMaps
