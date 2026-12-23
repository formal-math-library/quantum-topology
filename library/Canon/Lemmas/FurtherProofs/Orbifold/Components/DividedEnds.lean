/-
Four-orbifolds with ends whose slices are divided into parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.PartOrientations
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerOver
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LocalAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits

/-!
# Divided ends

A four-orbifold has two lists of ends.  The slices of the second list are the parts of those of the
first one, and the ends correspond.  Then both lists have the same symmetries, limits and
cylindrical families.  With one incoming and one outgoing end in the first list, the signs of the
solutions agree up to the signs of the limits.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.AreParts.forall_mem_innerOver_iff`: automorphisms which are
  gauge transformations over some sets.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.symmetries_eq_of_parts`: **the symmetries.**
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.withLimits_eq_of_parts`: the connections with
  given limits.
* `FurtherProofs.Orbifold.Family.IsCylindrical.of_parts`: cylindrical families.
* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts.ArePartSigns.sgn_eq`: **the signs of
  regular solutions.**
-/

open scoped Manifold Quaternion
open Set Function Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

section Given

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ κ' : Type*} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {f : κ' → κ}
  {j : ∀ e, OpenPartialHomeomorph (N' e).Slice (N (f e)).Slice}

/-- **Automorphisms which are gauge transformations over sets**, on the slices and on their
parts. -/
theorem SliceDatum.AreParts.forall_mem_innerOver_iff (h : AreParts N' N f j)
    {U : ∀ k, (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {O : ∀ k, Set (N k).Slice} :
    (∀ e, U (f e) ∘ j e ∈ (N' e).bundle.innerOver {y | j e y ∈ O (f e)}) ↔
      ∀ k, U k ∈ (N k).bundle.innerOver (O k) := by
  have h0 (e : κ') (y : (N' e).Slice) := QuaternionBundle.isAutomorphismAt_comp_iff
    (U := U (f e)) (h.isClopenPart e).isIdentification ((h.isClopenPart e).mem_source y)
  refine ⟨fun hU => ?_, fun hU e => ?_⟩
  · choose hU v hv using hU
    let i := (Equiv.ofBijective _ h.bijective).symm
    have h1 (e : κ') (z : (N' e).Slice) : i ⟨f e, j e z⟩ = ⟨e, z⟩ :=
      (Equiv.ofBijective _ h.bijective).symm_apply_apply ⟨e, z⟩
    have h2 (e : κ') : (fun y => v (i ⟨f e, y⟩).1 (i ⟨f e, y⟩).2) ∘ j e = v e := funext fun z => by
      rw [comp_apply, h1]
    refine fun k => ⟨QuaternionBundle.mem_automorphisms_iff.2 fun y => ?_,
      fun y => v (i ⟨k, y⟩).1 (i ⟨k, y⟩).2, fun y hy => ?_⟩
    all_goals
      obtain ⟨⟨e, z⟩, h3⟩ := h.bijective.2 ⟨k, y⟩
      obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h3
      obtain rfl := eq_of_heq h3
    · exact (h0 e z).1 (QuaternionBundle.mem_automorphisms_iff.1 (hU e) z)
    · obtain ⟨h4, h5, h6⟩ := hv e z hy
      have h7 := congrFun (h2 e) z
      refine ⟨(MetricBundle.IsIdentification.isSmoothAt_comp_iff
        (h.isClopenPart e).isIdentification ((h.isClopenPart e).mem_source z)).1 ?_,
          (congrArg norm h7).trans h5, fun q => (h6 q).trans
            (congrArg (fun w => w * q * w⁻¹) h7.symm)⟩
      rwa [h2]
  · obtain ⟨hU, v, hv⟩ := hU (f e)
    refine ⟨QuaternionBundle.mem_automorphisms_iff.2 fun y => (h0 e y).2
      (QuaternionBundle.mem_automorphisms_iff.1 hU _), v ∘ j e, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hv _ hy
    exact ⟨(MetricBundle.IsIdentification.isSmoothAt_comp_iff (h.isClopenPart e).isIdentification
      ((h.isClopenPart e).mem_source y)).2 h1, h2⟩

omit [J.Boundaryless] in
/-- The parts of a family of slices over a sum. -/
theorem SliceDatum.AreLocalParts.of_sum {κ₁ κ₂ κ₁' κ₂' : Type*} {N : κ₁ ⊕ κ₂ → SliceDatum J}
    {N' : κ₁' ⊕ κ₂' → SliceDatum J} {f₁ : κ₁' → κ₁} {f₂ : κ₂' → κ₂}
    {j : ∀ e, OpenPartialHomeomorph (N' e).Slice (N (Sum.map f₁ f₂ e)).Slice}
    (h₁ : AreLocalParts (fun e => N' (.inl e)) (fun k => N (.inl k)) f₁ fun e => j (.inl e))
    (h₂ : AreLocalParts (fun e => N' (.inr e)) (fun k => N (.inr k)) f₂ fun e => j (.inr e)) :
    AreLocalParts N' N (Sum.map f₁ f₂) j := by
  obtain ⟨N₁, N₂, rfl⟩ : ∃ N₁ N₂, N = Sum.elim N₁ N₂ := ⟨_, _, (Sum.elim_comp_inl_inr N).symm⟩
  obtain ⟨N₁', N₂', rfl⟩ : ∃ N₁ N₂, N' = Sum.elim N₁ N₂ := ⟨_, _, (Sum.elim_comp_inl_inr N').symm⟩
  obtain ⟨j₁, j₂, rfl⟩ : ∃ j₁ j₂, j = sumInclusion (N₁ := N₁) (N₂ := N₂) (N₁' := N₁') (N₂' := N₂')
      (f₁ := f₁) (f₂ := f₂) j₁ j₂ :=
    ⟨fun e => j (.inl e), fun e => j (.inr e), funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  exact h₁.sum (N₁ := N₁) (N₂ := N₂) (N₁' := N₁') (N₂' := N₂') h₂

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W : F.Ends N ε} {W' : F.Ends N' ε'} (hε : ∀ e, ε' e = ε (f e))
  (hW : ∀ e p, (W'.endAt e).map p = (W.endAt (f e)).map (p.1, j e p.2))

/-- The late times on all ends. -/
private theorem forall_lt_mul_iff (hε : ∀ k, ε k * ε k = 1) {R : ℝ} {p : κ → ℝ → Prop} :
    (∀ k t, R < ε k * t → p k t) ↔ ∀ t > R, ∀ k, p k (ε k * t) :=
  ⟨fun h t ht k => h k _ (by rwa [← mul_assoc, hε, one_mul]), fun h k t ht => by
    have h1 := h _ ht k
    rwa [← mul_assoc, hε, one_mul] at h1⟩

namespace QuaternionBundle.Ends

include hε hW

/-- **The symmetries** for ends in parts. -/
theorem symmetries_eq_of_parts (h : SliceDatum.AreParts N' N f j) (O : ∀ k, Set (N k).Slice) :
    W'.symmetries (fun e => (N' e).bundle.innerOver {y | j e y ∈ O (f e)}) =
      W.symmetries fun k => (N k).bundle.innerOver (O k) := by
  ext U
  refine and_congr_right fun _ => exists_congr fun R => ?_
  rw [forall_lt_mul_iff W.sign_mul_self, forall_lt_mul_iff W'.sign_mul_self]
  refine forall₂_congr fun t _ => Iff.trans ?_ (h.forall_mem_innerOver_iff
    (U := fun k y => U ((W.endAt k).map (ε k * t, y))))
  refine forall_congr' fun e => ?_
  simp only [hW, hε]
  rfl

omit [J.Boundaryless] [I.Boundaryless] in
/-- The times of ends in parts. -/
theorem max_time_eq_of_parts (h : SliceDatum.AreParts N' N f j) {R : ℝ} (hR : 0 ≤ R)
    (x : M) : max R (W'.time x) = max R (W.time x) := by
  have h1 {e : κ'} {p : ℝ × (N' e).Slice} (hp : p ∈ (W'.endAt e).map.source) :
      W'.time ((W'.endAt e).map p) = W.time ((W'.endAt e).map p) := by
    refine (W'.isEndSystem.apply_map e p hp).trans ?_
    rw [hW]
    refine .trans ?_ (W.isEndSystem.apply_map (f e) (p.1, j e p.2) ?_).symm
    · exact congrArg (· * p.1) (hε e)
    · have h2 := ((W'.endAt e).mem_source_map p).1 hp
      rw [hε] at h2
      exact ((W.endAt (f e)).mem_source_map _).2 h2
  by_cases hx : 0 < W'.time x
  · obtain ⟨e, p, hp, rfl⟩ := W'.isEndSystem.exists_map_eq hx
    exact congrArg _ (h1 hp)
  by_cases hx' : 0 < W.time x
  · obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx'
    obtain ⟨⟨e, z⟩, h3⟩ := h.bijective.2 ⟨k, y⟩
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h3
    obtain rfl := eq_of_heq h3
    have h4 := h1 (e := e) (p := (t, z)) (((W'.endAt e).mem_source_map _).2
      (hε e ▸ ((W.endAt (f e)).mem_source_map _).1 hp))
    rw [hW] at h4
    exact congrArg _ h4
  rw [max_eq_left ((not_lt.1 hx).trans hR), max_eq_left ((not_lt.1 hx').trans hR)]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  (hS : SliceDatum.AreLocalParts N' N f j)
include hS

omit [I.Boundaryless] in
/-- **The connections with given limits** at ends in parts. -/
theorem withLimits_eq_of_parts {x : ∀ k, (N k).CriticalClass} {x' : ∀ e, (N' e).CriticalClass}
    (hx : ∀ e, x' e = hS.restrictClass e (x (f e))) : W'.withLimits x' = W.withLimits x := by
  rw [← W.withLimits_divide hε hS x, funext hx]
  refine ext fun A => exists₂_congr fun A₀ R => and_congr_right' (and_congr_right'
    (forall_congr' fun e => exists_congr fun B => and_congr_right' (forall₃_congr fun t y _ => ?_)))
  exact (congrArg (fun x => A₀ x = InstantonKnot.liftForm (B.1 y)) (hW e (t, y))).to_iff

/-- **Cylindrical families** for ends in parts. -/
theorem _root_.FurtherProofs.Orbifold.Family.IsCylindrical.of_parts {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} (hP : P.IsCylindrical W) :
    P.IsCylindrical W' where
  isStraight := hP.isStraight
  isAdapted := by
    obtain ⟨R, hR⟩ := (hP.divide hε hS).isAdapted
    refine ⟨R, fun e A hA t y ht => ?_⟩
    have h1 (y : (N' e).Slice) := hW e (t, y)
    have h2 : (W'.toEnd e).slice A t = ((W.divide hS.toAreParts hε).toEnd e).slice A t :=
      funext fun y => congrArg (fun x => WithLp.toLp 2 fun i : Fin 3 => A x i.succ) (h1 y)
    exact (congrArg (P.fixedTerm.toFun A) (h1 y)).trans ((hR e A hA t y ht).trans
      (congrArg (fun a => InstantonKnot.liftForm ((N' e).term.toFun a y)) h2.symm))
  exists_isLocalOver := by
    obtain ⟨R, h1, h2⟩ := hP.exists_isLocalOver
    have h3 (x : M) : max (max R 0) (W'.time x) = max (max R 0) (max R (W.time x)) := by
      rw [max_time_eq_of_parts hε hW hS.toAreParts (le_max_right R 0), ← max_assoc,
        max_eq_left (le_max_left R 0)]
    have h4 (x y : M) (h : max R (W.time y) = max R (W.time x)) :
        max (max R 0) (W'.time y) = max (max R 0) (W'.time x) := by
      rw [h3, h3, h]
    exact ⟨max R 0, h1.mono h4, fun m => (h2 m).mono h4⟩

end QuaternionBundle.Ends

end Given

section Signs

open FurtherProofs.Orbifold.LongNeck (bothSigns)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {π π' : Type*}
  {N : Fin 1 ⊕ Fin 1 → SliceDatum J} {P : π ⊕ π' → SliceDatum J}
  {j : ∀ a, OpenPartialHomeomorph (P (.inl a)).Slice (N (.inl 0)).Slice}
  {j' : ∀ a, OpenPartialHomeomorph (P (.inr a)).Slice (N (.inr 0)).Slice}
  {D : ∀ k, (N k).NormalSigns} {DP : ∀ e, (P e).NormalSigns}
  {h : (D (.inl 0)).HasParts (fun a => DP (.inl a)) j}
  {h' : (D (.inr 0)).HasParts (fun a => DP (.inr a)) j'}
  {W : F.Ends N (Sum.elim (fun _ => -1) fun _ => 1)}
  {W' : F.Ends P (Sum.elim (fun _ => -1) fun _ => 1)}
  {x : ∀ k, (N k).CriticalClass} {x' : ∀ e, (P e).CriticalClass} [Fintype π] [Fintype π']
  [DecidableEq π] [DecidableEq π'] {r : π ⊕ π' → ℕ} {c : (N (.inl 0)).CriticalClass → ℤˣ}
  {c' : (N (.inr 0)).CriticalClass → ℤˣ} {w : F.TwoForm} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {Q : Family F Λ} {o : ∀ x, Q.Signs (W.withLimits x)}
  {o' : ∀ x, Q.Signs (W'.withLimits x)}

/-- **The signs of regular solutions** for whole ends and for ends in parts. -/
theorem SliceDatum.NormalSigns.HasParts.ArePartSigns.sgn_eq
    (hi : ∀ a p, (W'.endAt (.inl a)).map p = (W.endAt (.inl 0)).map (p.1, j a p.2))
    (ho : ∀ a p, (W'.endAt (.inr a)).map p = (W.endAt (.inr 0)).map (p.1, j' a p.2))
    (hx : ∀ a, x' (.inl a) = h.restrictClass a (x (.inl 0)))
    (hx' : ∀ a, x' (.inr a) = h'.restrictClass a (x (.inr 0)))
    (hc : h.ArePartSigns (fun a => r (.inl a)) c) (hc' : h'.ArePartSigns (fun a => r (.inr a)) c')
    (hr : Injective fun a => r (.inl a)) (hr' : Injective fun a => r (.inr a))
    (hN : ∀ k, (N k).term.IsRegular) (hP : ∀ e, (P e).term.IsRegular)
    (hw : W.IsAtEnds (fun k => (D k).unitForm) w) (hQ : Q.IsCylindrical W)
    (hQ' : Q.IsCylindrical W') (hoi : ∀ x, (o x).IsInvariant) (hoi' : ∀ x, (o' x).IsInvariant)
    (hoσ : W.IsOrientedBy D (fun _ => 0) w o) (hoσ' : W'.IsOrientedBy DP r w o')
    {z : Λ × (M → FormSpace)} (hz : z.2 ∈ W.withLimits x) (hzf : F.theory.IsField z.2)
    (hzr : (Q.problem fun _ _ => ()).IsRegular z) :
    (o' x').sgn z ((Q.problem fun _ _ => ()).linearization z) =
      c (x (.inl 0)) * c' (x (.inr 0)) *
        (o x).sgn z ((Q.problem fun _ _ => ()).linearization z) := by
  obtain ⟨N, N', rfl⟩ : ∃ N₁ N₂, N = Sum.elim (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₂ :=
    ⟨N (.inl 0), N (.inr 0), funext (Sum.rec (fun k => by rw [Subsingleton.elim k 0]; rfl)
      fun k => by rw [Subsingleton.elim k 0]; rfl)⟩
  obtain ⟨D, D', rfl⟩ : ∃ D₁ D₂, D = bothSigns (fun _ : Fin 1 => D₁) fun _ : Fin 1 => D₂ :=
    ⟨D (.inl 0), D (.inr 0), funext (Sum.rec (fun k => by rw [Subsingleton.elim k 0]; rfl)
      fun k => by rw [Subsingleton.elim k 0]; rfl)⟩
  have h1 := ArePartSigns.isMultiple hi ho hx hx' hc hc' hr hr' (hN (.inl 0)) (hN (.inr 0)) hP hw
    hQ hQ' hoi hoi' hoσ hoσ'
  obtain ⟨L, hL, i⟩ := hzr
  rw [hL.linearization_eq]
  have h2 : z.2 ∈ W'.withLimits x' := (withLimits_eq (h := h) (h' := h') hi ho hx hx').ge hz
  refine (dif_pos h2).trans (.trans ?_ (congrArg (_ * ·) (dif_pos hz).symm))
  exact (h1 ⟨z, hz⟩ ((InstantonKnot.corner_bordered L).trans (hL.fieldOperator_eq hzf).symm)
    (InstantonKnot.isInvertible_bordered i)).trans (congrArg (· * _) (Units.val_mul _ _))

end Signs

end FurtherProofs.Orbifold
