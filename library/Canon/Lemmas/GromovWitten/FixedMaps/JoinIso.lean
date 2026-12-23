/-
Isomorphisms of stable maps with discs joined to them.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DiscTurns
import Canon.Lemmas.GromovWitten.FixedMaps.Join
import Canon.Lemmas.GromovWitten.FixedMaps.Stabilizer

/-!
# Isomorphisms of stable maps with discs joined to them

An isomorphism of two maps that consist of discs and a closed stable map consists of rotations of
the discs and an isomorphism of the closed stable maps.  So the circle fixes such a map if and only
if it fixes the closed one, and a disc of winding `μ` adds a factor `μ` to the number of
automorphisms.

## Main definitions

* `GromovWitten.FixedMaps.BorderedMap.automorphisms`: the automorphisms, a group of permutations.

## Main results

* `GromovWitten.FixedMaps.isIso_smul_join_iff`
* `GromovWitten.FixedMaps.toModuli_join_eq_iff`
* `GromovWitten.FixedMaps.toModuli_join_mem_fixedLocus`
* `GromovWitten.FixedMaps.card_automorphisms_join`
-/

open BorderedRiemannSurface Canon.Models CayleyDisc FloerTheory.BorderedNice Set
open SkeinsOnBranes StableMappingClass.Moduli
open scoped ContDiff Manifold

attribute [local instance] RiemannSphereOnePoint.sphereChartedSpace
  RiemannSphereOnePoint.sphere_isManifold RiemannSphereOnePoint.sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- The nodes are those of the closed curve and, for each of the first `h` marked points, one that
joins it to the centre of a disc. -/
theorem nodePairs_joinCurve {h n : ℕ} (C : NodalCurve (h + n)) : (joinCurve C).nodePairs =
    Sym2.map Sum.inl '' C.nodePairs ∪
      range fun j : Fin h => s(Sum.inl (C.mark (j.castAdd n)), Sum.inr (discCentre j)) := by
  have h1 (k) := congrArg (fun p => s(p.1, p.2)) (joinNode_castAdd C k)
  have h2 (j) := congrArg (fun p => s(p.1, p.2)) (joinNode_natAdd C j)
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Fin.addCases with
    | left k => exact .inl ⟨_, ⟨k, rfl⟩, (h1 k).symm⟩
    | right j => exact .inr ⟨j, (h2 j).symm⟩
  · rintro (⟨_, ⟨k, rfl⟩, rfl⟩ | ⟨j, rfl⟩)
    exacts [⟨k.castAdd h, h1 k⟩, ⟨j.natAdd C.nodes, h2 j⟩]

variable {P Q : ℕ} {g n d h : ℕ} {μ : Fin h → ℕ} {ε : ℝ} {hP : 0 < P} {hQ : 0 < Q}
  {hμ : ∀ j, 0 < μ j} {F F' : StableMap g (h + n) d}
  {hF : ∀ j : Fin h, F.toFun (F.curve.mark (j.castAdd n)) = (0 : ℂ)}
  {hF' : ∀ j : Fin h, F'.toFun (F'.curve.mark (j.castAdd n)) = (0 : ℂ)}

/-- **The isomorphisms** of a map with discs, turned by `c`, to another one are the isomorphisms of
the closed maps together with rotations of the discs by roots of `c`. -/
theorem isIso_smul_join_iff (hPQ : P.Coprime Q) (c : Circle)
    {e : RiemannSurface.Biholomorph F.curve.carrier F'.curve.carrier}
    {e' : DiscFamily (Fin h) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ DiscFamily (Fin h)} :
    BorderedMap.IsIso (c • join ε hP hQ hμ F hF) (join ε hP hQ hμ F' hF') e e' ↔
      StableMap.IsIso (c ^ (-(P + Q) : ℤ) • F) F' e ∧
        ∃ ζ : Fin h → Circle, (∀ j, ζ j ^ μ j = c) ∧ e' = turnDiscsDiffeo ζ := by
  let σ : F.curve.carrier ⊕ DiscFamily (Fin h) ≃ F'.curve.carrier ⊕ DiscFamily (Fin h) :=
    e.toEquiv.sumCongr e'.toEquiv
  have hσ (z) : Sym2.map σ (Sym2.map Sum.inl z) = Sym2.map Sum.inl (Sym2.map e.toEquiv z) := by
    rw [Sym2.map_map, Sym2.map_map]
    rfl
  have hσ' (ζ : Fin h → Circle) (j) : turnDiscsDiffeo ζ (discCentre j) = discCentre j :=
    congrArg (DiscFamily.mk j) (val_injective (mul_zero _))
  have hN (F : StableMap g (h + n) d) (z : Sym2 F.curve.carrier) :
      Sym2.map Sum.inl z ∈ (joinCurve F.curve).nodePairs ↔ z ∈ F.curve.nodePairs := by
    rw [nodePairs_joinCurve]
    refine ⟨?_, fun hz => .inl (mem_image_of_mem _ hz)⟩
    rintro (⟨w, hw, hwz⟩ | ⟨j, hj⟩)
    · exact Sym2.map.injective Sum.inl_injective hwz ▸ hw
    · have h1 : Sum.inr (discCentre j) ∈ Sym2.map Sum.inl z := hj ▸ Sym2.mem_mk_right _ _
      obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 h1
      exact (Sum.inl_ne_inr hx).elim
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨ζ, hζ, h7⟩ := (forall_discCoord_eq_iff hPQ hμ).1 ⟨h4, fun p => (h5 (.inr p)).1⟩
    refine ⟨⟨?_, fun i => ?_, fun x => (h5 (.inl x)).2⟩, ζ, hζ, h7⟩
    · refine Subset.antisymm ?_ fun z hz => ?_
      · rintro _ ⟨w, hw, rfl⟩
        exact (hN F' _).1 ((hσ w).symm ▸ h2.le (mem_image_of_mem _ ((hN F w).2 hw)))
      · obtain ⟨w, hw, hwz⟩ := h2.ge ((hN F' z).2 hz)
        have h8 : Sym2.map e.toEquiv (Sym2.map e.toEquiv.symm z) = z := by
          rw [Sym2.map_map, e.toEquiv.self_comp_symm, Sym2.map_id, id]
        have h9 : w = Sym2.map Sum.inl (Sym2.map e.toEquiv.symm z) :=
          Sym2.map.injective σ.injective
            (hwz.trans ((congrArg (Sym2.map Sum.inl) h8).symm.trans (hσ _).symm))
        exact ⟨_, (hN F _).1 (h9 ▸ hw), h8⟩
    · induction i using Fin.addCases with
      | left j =>
        have h8 : s(Sum.inl (e.toEquiv (F.curve.mark (j.castAdd n))), Sum.inr (discCentre j)) ∈
            (joinCurve F'.curve).nodePairs := by
          have h9 := h2.le (mem_image_of_mem _ ((nodePairs_joinCurve F.curve).ge (.inr ⟨j, rfl⟩)))
          rw [← hσ' ζ j, ← h7]
          exact h9
        rw [nodePairs_joinCurve] at h8
        obtain ⟨w, -, hw⟩ | ⟨i, hi⟩ := h8
        · obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 (hw ▸ Sym2.mem_mk_right _ _)
          exact (Sum.inl_ne_inr hx).elim
        · obtain ⟨h9, h10⟩ | ⟨h9, -⟩ := Sym2.eq_iff.1 hi
          · obtain rfl := (DiscFamily.mk_eq_mk.1 (Sum.inr_injective h10)).1
            exact (Sum.inl_injective h9).symm
          · exact (Sum.inl_ne_inr h9).elim
      | right i => exact Sum.inl_injective (h3 i)
  · rintro ⟨⟨h1, h2, h3⟩, ζ, hζ, rfl⟩
    have h4 := (forall_discCoord_eq_iff hPQ hμ).2 ⟨ζ, hζ, rfl⟩
    refine ⟨isBiholomorphism_turnDiscs ζ, ?_, fun i => congrArg Sum.inl (h2 _), h4.1, ?_⟩
    · refine (congrArg (Sym2.map σ '' ·) (nodePairs_joinCurve F.curve)).trans
        (Eq.trans ?_ (nodePairs_joinCurve F'.curve).symm)
      rw [image_union, ← range_comp, ← image_comp, ← h1, ← image_comp]
      exact congrArg₂ (· ∪ ·) (congrArg (· '' _) (funext hσ)) (congrArg range (funext fun j =>
        congrArg₂ (fun a b => s(a, b)) (congrArg Sum.inl (h2 _)) (congrArg Sum.inr (hσ' ζ j))))
    · rintro (x | p)
      · exact ⟨funext fun i => (smul_zero _).symm, h3 x⟩
      · exact ⟨h4.2 p, congrArg _ (mul_zero _).symm⟩

/-- The circle has roots. -/
theorem exists_circle_pow_eq {m : ℕ} (hm : 0 < m) (c : Circle) : ∃ ζ : Circle, ζ ^ m = c :=
  ⟨Circle.exp (Complex.arg c / m), by
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne'),
      Circle.exp_arg]⟩

/-- The circle acts on the maps with discs through its action on the closed maps. -/
theorem smul_toModuli_join_eq_iff (hPQ : P.Coprime Q) (c : Circle) :
    c • (join ε hP hQ hμ F hF).toModuli = (join ε hP hQ hμ F' hF').toModuli ↔
      c ^ (-(P + Q) : ℤ) • F.toModuli = F'.toModuli := by
  rw [BorderedMap.smul_toModuli, BorderedMap.toModuli_eq_iff, StableMap.smul_toModuli,
    StableMap.toModuli_eq_iff]
  constructor
  · rintro ⟨e, e', h1⟩
    exact ⟨e, ((isIso_smul_join_iff hPQ c).1 h1).1⟩
  · rintro ⟨e, h1⟩
    choose ζ hζ using fun j => exists_circle_pow_eq (hμ j) c
    exact ⟨e, _, (isIso_smul_join_iff hPQ c).2 ⟨h1, ζ, hζ, rfl⟩⟩

/-- Two maps with discs are isomorphic if and only if the closed maps are. -/
theorem toModuli_join_eq_iff (hPQ : P.Coprime Q) :
    (join ε hP hQ hμ F hF).toModuli = (join ε hP hQ hμ F' hF').toModuli ↔
      F.toModuli = F'.toModuli := by
  simpa using smul_toModuli_join_eq_iff (ε := ε) (hP := hP) (hQ := hQ) (hμ := hμ) (hF := hF)
    (hF' := hF') hPQ 1

/-- The circle **fixes** a map with discs if and only if it fixes the closed map. -/
theorem toModuli_join_mem_fixedLocus (hPQ : P.Coprime Q) :
    (join ε hP hQ hμ F hF).toModuli ∈ BorderedMap.fixedLocus P Q ε g n d μ ↔
      F.toModuli ∈ fixedLocus g (h + n) d := by
  refine (forall_congr' fun c => smul_toModuli_join_eq_iff hPQ c).trans
    ⟨fun h1 c => ?_, fun h1 c => h1 _⟩
  obtain ⟨b, rfl⟩ := exists_circle_pow_eq (Nat.add_pos_left hP Q) c
  have h2 := h1 b⁻¹
  rw [inv_zpow', neg_neg] at h2
  exact_mod_cast h2

/-- The automorphisms of a stable map with boundary, as permutations of the normalisation. -/
def BorderedMap.automorphisms (u : BorderedMap P Q ε g n d μ) :
    Subgroup (Equiv.Perm u.curve.carrier) where
  carrier := {σ | ∃ e e', BorderedMap.IsIso u u e e' ∧ e.toEquiv.sumCongr e'.toEquiv = σ}
  one_mem' := ⟨_, _, u.isIso_refl, Equiv.sumCongr_refl⟩
  mul_mem' := by
    rintro _ _ ⟨e, e', he, rfl⟩ ⟨f, f', hf, rfl⟩
    exact ⟨_, _, hf.trans he, by ext (x | x) <;> rfl⟩
  inv_mem' := by
    rintro _ ⟨e, e', he, rfl⟩
    exact ⟨_, _, he.symm, rfl⟩

theorem BorderedMap.isIso_one_smul_iff {u u' : BorderedMap P Q ε g n d μ}
    {e : RiemannSurface.Biholomorph u.curve.closed u'.curve.closed}
    {e' : u.curve.bordered ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u'.curve.bordered} :
    BorderedMap.IsIso ((1 : Circle) • u) u' e e' ↔ BorderedMap.IsIso u u' e e' :=
  and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (forall_congr' fun p =>
    and_congr (Eq.congr_right (turnCoord_one P Q _)) (Eq.congr_right (by
      show turn (1 ^ (-(P + Q) : ℤ)) _ = _
      rw [one_zpow, turn_one]))))))

/-- The isomorphisms of maps with discs. -/
theorem isIso_join_iff (hPQ : P.Coprime Q)
    {e : RiemannSurface.Biholomorph F.curve.carrier F'.curve.carrier}
    {e' : DiscFamily (Fin h) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ DiscFamily (Fin h)} :
    BorderedMap.IsIso (join ε hP hQ hμ F hF) (join ε hP hQ hμ F' hF') e e' ↔
      StableMap.IsIso F F' e ∧
        ∃ ζ : Fin h → Circle, (∀ j, ζ j ^ μ j = 1) ∧ e' = turnDiscsDiffeo ζ := by
  have h1 : StableMap.IsIso ((1 : Circle) ^ (-(P + Q) : ℤ) • F) F' e ↔ StableMap.IsIso F F' e :=
    and_congr_right' (and_congr_right' (forall_congr' fun x => Eq.congr_right (by
      rw [StableMap.smul_toFun, one_zpow, turn_one])))
  exact BorderedMap.isIso_one_smul_iff.symm.trans
    ((isIso_smul_join_iff hPQ 1).trans (and_congr_left' h1))

/-- The rotations of the discs that preserve the map `t ↦ (t^(Q μ_j), t^(P μ_j), 0)`. -/
theorem card_turns (hμ : ∀ j, 0 < μ j) :
    Nat.card (∀ j, {ζ : Circle // ζ ^ μ j = 1}) = ∏ j, μ j := by
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun j _ => card_circle_pow_eq_one (hμ j)

/-- **The number of automorphisms.**  A disc of winding `μ_j` contributes its `μ_j` rotations. -/
theorem card_automorphisms_join (hPQ : P.Coprime Q) :
    Nat.card (join ε hP hQ hμ F hF).automorphisms = Nat.card F.automorphisms * ∏ j, μ j := by
  let G (p : F.automorphisms × ∀ j, {ζ : Circle // ζ ^ μ j = 1}) :
      (join ε hP hQ hμ F hF).automorphisms :=
    ⟨p.1.1.sumCongr (turnDiscsDiffeo fun j => (p.2 j).1).toEquiv, by
      obtain ⟨e, he, h1⟩ := p.1.2
      exact ⟨e, _, (isIso_join_iff hPQ).2 ⟨he, _, fun j => (p.2 j).2, rfl⟩,
        congrArg (Equiv.sumCongr · _) h1⟩⟩
  have hG : Function.Bijective G := by
    refine ⟨fun p q hpq => ?_, ?_⟩
    · have h1 (x) := Equiv.congr_fun (congrArg Subtype.val hpq) x
      have h2 : (fun j => (p.2 j).1) = fun j => (q.2 j).1 :=
        turnDiscs_injective (funext fun x => Sum.inr_injective (h1 (.inr x)))
      exact Prod.ext (Subtype.ext (Equiv.ext fun x => Sum.inl_injective (h1 (.inl x))))
        (funext fun j => Subtype.ext (congrFun h2 j))
    · rintro ⟨_, e, e', he, rfl⟩
      obtain ⟨h1, ζ, hζ, rfl⟩ := (isIso_join_iff hPQ).1 he
      exact ⟨(⟨_, e, h1, rfl⟩, fun j => ⟨ζ j, hζ j⟩), rfl⟩
  rw [← Nat.card_congr (.ofBijective G hG), Nat.card_prod, card_turns hμ]

end GromovWitten.FixedMaps
