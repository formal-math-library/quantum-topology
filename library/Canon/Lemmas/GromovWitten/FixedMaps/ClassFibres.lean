/-
The virtual class and the virtual normal bundle of the fixed maps, by their fibres.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ConifoldFibres
import Canon.Lemmas.GromovWitten.FixedMaps.DefRepresentation
import Canon.Lemmas.GromovWitten.FixedMaps.FibreUniqueness
import Canon.Lemmas.GromovWitten.FixedMaps.FixedClasses
import Canon.Lemmas.GromovWitten.FixedMaps.MarkFibre

/-!
# The virtual normal bundle by its fibres

At a stable map `f` from a curve `C` to the resolved conifold `X` the virtual tangent space of the
space of stable maps is `H⁰(C, f^*TX) + Def C - H¹(C, f^*TX) - Aut C`.  We show that the virtual
class of the space of fixed maps and the Euler class of its virtual normal bundle are those of the
bundles with these fibres.

## Main definitions

* `GromovWitten.FixedMaps.NaturalRepresentation.fixed`: the part that the torus does not move.
* `GromovWitten.FixedMaps.NaturalRepresentation.virtualPositive`,
  `NaturalRepresentation.virtualNegative`: the two sides of the virtual tangent space.

## Main results

* `GromovWitten.FixedMaps.FixedSpace.pullback_glue_virtualClass_eq`
* `GromovWitten.FixedMaps.FixedSpace.pullback_glue_normalClass_eq`
* `GromovWitten.FixedMaps.FixedSpace.pullback_glue_psi_eq`
-/

open Filter GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

namespace NaturalRepresentation

/-- The **part that the torus does not move**: the kernel of its action. -/
def fixed (E : NaturalRepresentation Γ m) : NaturalRepresentation Γ m where
  space A := LinearMap.ker (E.action A)
  action A := 0
  map {A A'} I := (E.map I).restrict fun x hx => by
    rw [LinearMap.mem_ker, ← E.map_action, LinearMap.mem_ker.1 hx, map_zero]
  map_action I x := map_zero _
  TendsTo h x x₀ := E.TendsTo h (fun k => (x k).1) x₀.1

/-- The **tensor product** with a line of the torus of weight `z`. -/
def twist (E : NaturalRepresentation Γ m) (z : ℂ) : NaturalRepresentation Γ m where
  space := E.space
  addCommGroup := E.addCommGroup
  module := E.module
  action A := E.action A + z • LinearMap.id
  map := E.map
  map_action I x := by
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, E.map_action]
    exact congrArg (_ + ·) (map_smul (E.map I) z x)
  TendsTo := E.TendsTo

variable (Γ m)

/-- A constant line on which the torus acts with the weight `w`. -/
def line (w : ℂ) : NaturalRepresentation Γ m where
  space _ := ℂ
  action _ := w • LinearMap.id
  map _ := LinearMap.id
  map_action _ _ := rfl
  TendsTo _ x x₀ := Tendsto x atTop (nhds x₀)

/-- The **positive part of the virtual tangent space** at a stable map `f` from a curve `C`: the
sections `H⁰(C, f^*TX)` and the deformations of the domain.  At the first `h` marked points discs
are joined to `C`, whose tangent lines there have the weights `x`, so that the domain has these
nodes too. -/
def virtualPositive (x : Fin h → ℂ) (t : ℂ) (α : Fin 3 → ℂ) : NaturalRepresentation Γ m :=
  (tangentSections Γ m t α).prod ((movingDeformations Γ m t).prod
    (.pi fun i => (tangentLines Γ m t (i.castAdd n)).twist (x i)))

/-- The **negative part of the virtual tangent space**: the obstructions `H¹(C, f^*TX)` and the
infinitesimal automorphisms of the domain, and for every disc the tangent space of `X` at its node,
on which the sections on both sides agree. -/
def virtualNegative (t : ℂ) (α : Fin 3 → ℂ) : NaturalRepresentation Γ m :=
  (tangentObstructions Γ m t α).prod ((automorphisms Γ m t).moving.prod
    (.pi fun _ : Fin h => .pi fun l => line Γ m (α l)))

end NaturalRepresentation

namespace TorusBundle

variable {B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
  {E : NaturalRepresentation Γ m}

/-- The bundle of the fixed parts. -/
theorem HasFibres.fixed (hB : B.HasFibres E) : B.fixed.HasFibres E.fixed := by
  classical
  obtain ⟨ε, h1, h2, h3⟩ := hB
  have h4 (A x i) : ε A (E.action A x) i = B.weight i • ε A x i := congrFun (h1 A x) i
  let δ (A : AssembledMap Γ m) : E.fixed.space A →ₗ[ℂ] B.fixed.fibre A.part :=
    B.project A.part _ ∘ₗ (ε A).toLinearMap ∘ₗ Submodule.subtype _
  have h5 (A x) : B.extend A.part _ (δ A x) = ε A x.1 := extend_project fun i hi => by
    have h6 := h4 A x.1 i
    rw [LinearMap.mem_ker.1 x.2, map_zero] at h6
    exact (smul_eq_zero.1 h6.symm).resolve_left hi
  refine ⟨fun A => .ofBijective (δ A) ⟨fun x y h => Subtype.ext ((ε A).injective ?_), fun q => ?_⟩,
    fun A x => funext fun i => ?_, fun I x => funext fun i => congrFun (h2 I x.1) i.1,
    fun {A D _} H x x₀ => (h3 H _ _).trans ?_⟩
  · rw [← h5, ← h5, h]
  · refine ⟨⟨(ε A).symm (B.extend A.part (B.weight · = 0) q), LinearMap.mem_ker.2
      ((ε A).injective (funext fun i => (h4 A _ i).trans ?_))⟩, ?_⟩
    · rw [LinearEquiv.apply_symm_apply, map_zero]
      by_cases hi : B.weight i = 0
      · rw [hi, zero_smul]
        rfl
      · rw [extend_of_neg hi, smul_zero]
        rfl
    · refine Eq.trans (congrArg (B.project A.part _) ((ε A).apply_symm_apply _)) ?_
      exact project_extend q
  · exact ((congrFun (map_zero (δ A)) i).trans (zero_smul ℂ (δ A x i)).symm).trans
      (congrArg (· • δ A x i) i.2.symm)
  · rw [← tendsToVector_extend_iff]
    exact iff_of_eq (congrArg₂ _ (funext fun k => (h5 (D k) (x k)).symm) (h5 A x₀).symm)

theorem HasFibres.twist (hB : B.HasFibres E) (z : ℂ) : (B.twist z).HasFibres (E.twist z) := by
  obtain ⟨ε, h1, h2, h3⟩ := hB
  refine ⟨ε, fun A x => ?_, h2, h3⟩
  refine ((ε A).map_add _ _).trans (funext fun i => ?_)
  refine Eq.trans ?_ (add_smul _ _ _).symm
  exact congrArg₂ (· + ·) (congrFun (h1 A x) i) (congrFun ((ε A).map_smul z x) i)

variable (Γ m) in
theorem hasFibres_line (v : Fin a ⊕ Fin b) (w : ℂ) :
    (line v w : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)).HasFibres
      (.line Γ m w) :=
  .single (fun _ => (LinearEquiv.funUnique Unit ℂ ℂ).symm) (fun _ _ => rfl) (fun _ _ => rfl)
    fun H _ _ => Iff.symm ((CurveBundle.tendsToVector_trivial_iff (H _)).trans
      (tendsto_pi_nhds.trans ⟨fun h => h (), fun h _ => h⟩))

end TorusBundle

variable (Γ m)

/-- **The virtual tangent space** is that of the bundles over the space of fixed maps. -/
theorem hasFibres_virtualPositive (x : Fin h → ℂ) {t : ℂ} (ht : t ≠ 0) (α : Fin 3 → ℂ) :
    ((conifoldSections Γ m t α).sum ((defBundle Γ m t).sum (nodeBundle Γ m x t))).HasFibres
      (.virtualPositive Γ m x t α) :=
  (hasFibres_conifoldSections Γ m t α).sum ((hasFibres_defBundle Γ m ht).sum
    (.pi fun i => (hasFibres_markBundle Γ m t (i.castAdd n)).twist (x i)))

theorem hasFibres_virtualNegative {t : ℂ} (ht : t ≠ 0) {α : Fin 3 → ℂ} (hα : α 0 = t) :
    ((conifoldObstructions Γ m t α).sum ((autBundle Γ m t).sum (nodeTangent Γ m α))).HasFibres
      (.virtualNegative Γ m t α) :=
  (hasFibres_conifoldObstructions Γ m hα).sum ((hasFibres_autBundle Γ m ht).sum
    (.pi fun i => .pi fun l => TorusBundle.hasFibres_line Γ m (.inl (Γ.leg i)) (α l)))

namespace FixedSpace

variable (G : NumberedGraph g h n d)

/-- There are maps with every numbered graph. -/
instance : Nonempty (AssembledMap G.graph G.mark) := by
  obtain ⟨f, i, j, hA⟩ := exists_isAssembly (N := numPoints G.graph G.mark)
    (fun _ hv => (if_neg hv).symm) G.exists_slot fun v => (Classical.arbitrary G.Space v).out
  exact ⟨⟨_, f, i, j, hA⟩⟩

variable {t : ℂ} {α : Fin 3 → ℂ}

/-- **The virtual class** of the space of fixed maps is the Euler class of every bundle whose fibres
are the obstructions `H¹(C, f^*TX)` that the torus does not move. -/
theorem pullback_glue_virtualClass_eq (hα : α 0 = t)
    {B : TorusBundle (fun v => (G.graph.genus v : ℕ)) (numPoints G.graph G.mark)}
    (hB : B.HasFibres (NaturalRepresentation.tangentObstructions G.graph G.mark t α).fixed) :
    ComplexCohomology.pullback ⟨G.glue, G.continuous_glue⟩ (virtualClass t α) =
      (B.eulerClass (two_lt_numPoints G.graph G.mark)).1 := by
  rw [pullback_glue_virtualClass, hB.eulerClass_eq (hasFibres_conifoldObstructions _ _ hα).fixed]
  rfl

/-- **The Euler class of the virtual normal bundle** of the space of fixed maps is the quotient of
those of any two bundles whose fibres are the parts of the virtual tangent space that the torus
moves. -/
theorem pullback_glue_normalClass_eq (x : Fin h → ℂ) (ht : t ≠ 0) (hα : α 0 = t)
    {B B' : TorusBundle (fun v => (G.graph.genus v : ℕ)) (numPoints G.graph G.mark)}
    (hB : B.HasFibres (NaturalRepresentation.virtualPositive G.graph G.mark x t α).moving)
    (hB' : B'.HasFibres (NaturalRepresentation.virtualNegative G.graph G.mark t α).moving) :
    ComplexCohomology.pullback ⟨G.glue, G.continuous_glue⟩ (normalClass x t α) =
      (B.eulerClass (two_lt_numPoints G.graph G.mark) *
        Ring.inverse (B'.eulerClass (two_lt_numPoints G.graph G.mark))).1 := by
  rw [pullback_glue_normalClass, hB.eulerClass_eq (hasFibres_virtualPositive _ _ x ht α).moving,
    hB'.eulerClass_eq (hasFibres_virtualNegative _ _ ht hα).moving]
  rfl

/-- **The cotangent line class** at a marked point is the negative of the Euler class of every
bundle whose fibres are the tangent lines there. -/
theorem pullback_glue_psi_eq (k : Fin n)
    {B : TorusBundle (fun v => (G.graph.genus v : ℕ)) (numPoints G.graph G.mark)}
    (hB : B.HasFibres (.tangentLines G.graph G.mark t (k.natAdd h))) :
    ComplexCohomology.pullback ⟨G.glue, G.continuous_glue⟩ (psi t k) =
      (-B.eulerClass (two_lt_numPoints G.graph G.mark)).1 := by
  rw [pullback_glue_psi, hB.eulerClass_eq (hasFibres_markBundle _ _ t (k.natAdd h))]

end FixedSpace

end GromovWitten.FixedMaps
