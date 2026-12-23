/-
Functions and one-forms on a framed four-manifold from their coordinates on a torus end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.EndTube
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndPair
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Descend

/-!
# Functions and forms from their coordinates on a torus end

A function of the coordinates of a torus end which is periodic and twisted is a twisted function on
the manifold, and it can be continued by any twisted function.  The same holds for one-forms.

## Main results

* `FurtherProofs.PropertyP.IsTorusTime.exists_function`: functions.
* `FurtherProofs.PropertyP.IsTorusTime.exists_form`: one-forms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

namespace TorusEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} (Φ : TorusEnd e G) {J : Set ℝ}

/-- A function of the coordinates which is periodic and twisted. -/
structure IsTwistedOn (q : G → ℍ[ℝ]) (J : Set ℝ) (f : Space 4 → ℍ[ℝ]) : Prop where
  isSlicePeriodic : IsSlicePeriodic Φ.length J f
  add_step (g : G) : ∀ y ∈ slab J, f (y + Φ.step g) = q g * f y * (q g)⁻¹

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The point with the coordinates of a point. -/
theorem torusPoint_torusCoord (y : Space 4) : torusPoint Φ.length (torusCoord Φ.length y) = y := by
  ext i
  refine Fin.cases (torusPoint_apply_zero _) (fun i => ?_) i
  rw [torusPoint_apply_succ]
  exact mul_inv_cancel_left₀ (Φ.length_pos i).ne' _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Points with the same image differ by a point of the lattice. -/
theorem coord_eq_iff {y z : Space 4} (hy : 0 < y 0) (hz : 0 < z 0) :
    Φ.coord y = Φ.coord z ↔ ∃ n : Fin 3 → ℤ, y = z + torusPoint Φ.length (0, fun i => n i) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨h0, n, hn⟩ : y 0 = z 0 ∧ ∃ m : Fin 3 → ℤ, ∀ i,
        (torusCoord Φ.length y).2 i = (torusCoord Φ.length z).2 i + m i :=
      (Φ.toFun_eq_iff _ _ _ _ hy hz).1 h
    refine ⟨n, ?_⟩
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [torusPoint_apply_zero, h0]
    · have h1 : (Φ.length i)⁻¹ * y i.succ = (Φ.length i)⁻¹ * z i.succ + n i := hn i
      have h2 := (Φ.length_pos i).ne'
      rw [PiLp.add_apply, torusPoint_apply_succ]
      field_simp at h1
      linarith
  · rintro ⟨n, rfl⟩
    exact Φ.coord_add_int hz n

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The group preserves the time. -/
theorem add_step_mem_slab (g : G) {y : Space 4} (hy : y ∈ slab J) : y + Φ.step g ∈ slab J := by
  simpa using add_smul_mem_slab (torusPoint_apply_zero _) hy 1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The group preserves the part of the end with given times. -/
theorem smul_mem_image_coord (g : G) (hJ : J ⊆ Ioi 0) {x : M} (hx : x ∈ Φ.coord '' slab J) :
    g • x ∈ Φ.coord '' slab J := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y + Φ.step g, Φ.add_step_mem_slab g hy, Φ.coord_add g (hJ hy)⟩

/-- The part of an end with times in an open set is open. -/
theorem image_coord_mem_nhds (he : IsLocalFrameOn I E ∞ e univ) (hJ : IsOpen J) (hJ0 : J ⊆ Ioi 0)
    {y : Space 4} (hy : y ∈ slab J) : Φ.coord '' slab J ∈ 𝓝 (Φ.coord y) := by
  refine Filter.mem_of_superset (image_mem_nhds (J := 𝓘(ℝ, ℝ × (Fin 3 → ℝ)))
    (hJ.preimage continuous_fst) (fun p hp => Φ.isLocalDiffeomorphAt he (hJ0 hp))
    (p := torusCoord Φ.length y) hy) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨torusPoint Φ.length p, torusPoint_mem_slab.2 hp, by
    rw [coord, torusCoord_torusPoint Φ.length_pos]⟩

/-- Functions on the manifold from periodic twisted functions of the coordinates of one end. -/
theorem exists_function (he : IsLocalFrameOn I E ∞ e univ) (hJ : IsOpen J) (hJ0 : J ⊆ Ioi 0)
    {f : Space 4 → ℍ[ℝ]} (hf : ContDiffOn ℝ ∞ f (slab J)) (hfJ : Φ.IsTwistedOn q J f)
    {F₀ : M → ℍ[ℝ]} (hF₀ : IsTwisted q F₀) :
    ∃ F : M → ℍ[ℝ], IsTwisted q F ∧ (∀ y ∈ slab J, F (Φ.coord y) = f y) ∧
      (∀ x, x ∉ Φ.coord '' slab J → F x = F₀ x) ∧
      ∀ y ∈ slab J, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ F (Φ.coord y) := by
  set S : Set (ℝ × (Fin 3 → ℝ)) := {p | p.1 ∈ J}
  have hS : IsOpen S := hJ.preimage continuous_fst
  have hmem : ∀ p ∈ S, torusPoint Φ.length p ∈ slab J := fun p hp => torusPoint_mem_slab.2 hp
  have hcoord : ∀ p, Φ.coord (torusPoint Φ.length p) = Φ.toFun p := fun p => by
    rw [coord, torusCoord_torusPoint Φ.length_pos]
  have himage : Φ.toFun '' S = Φ.coord '' slab J := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hmem p hp, hcoord p⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨torusCoord Φ.length y, hy, rfl⟩
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_descend (J := 𝓘(ℝ, ℝ × (Fin 3 → ℝ))) (K := 𝓘(ℝ, ℍ[ℝ]))
    hS (fun p hp => Φ.isLocalDiffeomorphAt he (hJ0 hp))
    (F := fun p => f (torusPoint Φ.length p))
    (hf.comp (torusPoint Φ.length).contDiff.contDiffOn hmem).contMDiffOn (fun p hp p' hp' h => by
      rw [← hcoord, ← hcoord, Φ.coord_eq_iff (hJ0 (hmem p hp)) (hJ0 (hmem p' hp'))] at h
      obtain ⟨n, hn⟩ := h
      rw [hn]
      exact hfJ.isSlicePeriodic _ (hmem p' hp') n) F₀
  rw [himage] at hF2
  have hF : ∀ y ∈ slab J, F (Φ.coord y) = f y := fun y hy =>
    (hF1 (torusCoord Φ.length y) hy).trans (congrArg f (Φ.torusPoint_torusCoord y))
  refine ⟨F, fun g x => ?_, hF, hF2, fun y hy => hF3 _ hy⟩
  by_cases hx : x ∈ Φ.coord '' slab J
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [← Φ.coord_add g (hJ0 hy), hF y hy, ← hfJ.add_step g y hy]
    exact hF _ (Φ.add_step_mem_slab g hy)
  · have hgx : g • x ∉ Φ.coord '' slab J := fun h => hx (by
      simpa using Φ.smul_mem_image_coord g⁻¹ hJ0 h)
    rw [hF2 x hx, hF2 _ hgx, hF₀ g x]

/-- The turn of the frame is invariant under the translations of the lattice and the group. -/
theorem turn_add (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ) (hJ : J ⊆ Ioi 0)
    {y : Space 4} (hy : y ∈ slab J) :
    (∀ n : Fin 3 → ℤ, Φ.turn (torusCoord Φ.length (y + torusPoint Φ.length (0, fun i => n i))).2 =
      Φ.turn (torusCoord Φ.length y).2) ∧
    ∀ g, Φ.turn (torusCoord Φ.length (y + Φ.step g)).2 = Φ.turn (torusCoord Φ.length y).2 := by
  let v : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let A : Fin 4 → Fin 4 → M → ℍ[ℝ] := fun j k _ => if k = j then v else 0
  have hA : ∀ j, IsConnection I (fun _ : G => 1) (A j) := fun j k => by
    refine ⟨contMDiff_const, fun _ => ?_, fun g x => by simp [A]⟩
    show (if k = j then v else 0).re = 0
    split_ifs <;> rfl
  have ht' : IsTwist e fun _ : G => (1 : ℍ[ℝ]) :=
    ⟨ht.contMDiff_smul, ht.eq_one_of_smul_eq, ht.mfderiv_smul, fun _ => norm_one,
      fun _ _ => Or.inl (one_mul 1).symm⟩
  have h1 : ∀ z ∈ slab J, ∀ i j, Φ.form he (A j) i z =
      Φ.turn (torusCoord Φ.length z).2 i j • v := fun z hz i j => by
    rw [Φ.form_apply (hJ hz)]
    simp [A]
  have hv : v ≠ 0 := fun h => one_ne_zero (congrArg (fun z : ℍ[ℝ] => z.imI) h)
  have h2 : ∀ a b : ℝ, a • v = b • v → a = b := fun a b h => smul_left_injective ℝ hv h
  constructor
  · refine fun n => Matrix.ext fun i j => h2 _ _ ?_
    rw [← h1 y hy, ← h1 _ (by simpa using add_smul_mem_slab (torusPoint_apply_zero _) hy 1)]
    exact Φ.isSlicePeriodic_form hJ i y hy n
  · refine fun g => Matrix.ext fun i j => h2 _ _ ?_
    rw [← h1 y hy, ← h1 _ (Φ.add_step_mem_slab g hy)]
    exact ((Φ.isTwistedTranslation_form (he := he) ht' (hA j) hJ g).apply_add i y hy).trans
      (by simp)

end TorusEnd

namespace IsTorusTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G} {J : κ → Set ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Points of different ends are different. -/
theorem coord_ne (h : IsTorusTime τ Φ) {k l : κ} (hkl : k ≠ l) {y z : Space 4} (hy : 0 < y 0)
    (hz : 0 < z 0) : (Φ k).coord y ≠ (Φ l).coord z := fun h1 => by
  have h2 := congrArg τ h1
  rw [TorusEnd.coord, TorusEnd.coord] at h2
  have h3 : y 0 = z 0 := (h.height k _ _ hy).symm.trans (h2.trans (h.height l _ _ hz))
  refine hkl (h.disjoint k l (y 0) (torusCoord (Φ k).length y).2 (torusCoord (Φ l).length z).2 hy
    (h1.trans ?_))
  rw [h3]
  rfl

/-- **Functions on the manifold** with given coordinates on all ends. -/
theorem exists_function [Finite κ] (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ)
    (hJ : ∀ k, IsOpen (J k) ∧ J k ⊆ Ioi 0) {f : κ → Space 4 → ℍ[ℝ]}
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) (slab (J k))) (hfJ : ∀ k, (Φ k).IsTwistedOn q (J k) (f k))
    {F₀ : M → ℍ[ℝ]} (hF₀ : IsTwisted q F₀) :
    ∃ F : M → ℍ[ℝ], IsTwisted q F ∧
      (∀ k, ∀ y ∈ slab (J k), F ((Φ k).coord y) = f k y ∧
        ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ F ((Φ k).coord y)) ∧
      ∀ x, (∀ k, x ∉ (Φ k).coord '' slab (J k)) → F x = F₀ x := by
  classical
  cases nonempty_fintype κ
  have key : ∀ s : Finset κ, ∃ F : M → ℍ[ℝ], IsTwisted q F ∧
      (∀ k ∈ s, ∀ y ∈ slab (J k), F ((Φ k).coord y) = f k y ∧
        ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ F ((Φ k).coord y)) ∧
      ∀ x, (∀ k ∈ s, x ∉ (Φ k).coord '' slab (J k)) → F x = F₀ x := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨F₀, hF₀, by simp, fun _ _ => rfl⟩
    | insert k s hk ih =>
      obtain ⟨F, hF, hFs, hF0⟩ := ih
      obtain ⟨F', h1, h2, h3, h4⟩ := (Φ k).exists_function he (hJ k).1 (hJ k).2 (hf k) (hfJ k) hF
      refine ⟨F', h1, fun l hl y hy => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_insert.1 hl with rfl | hl
        · exact ⟨h2 y hy, h4 y hy⟩
        · have hkl : l ≠ k := fun h => hk (h ▸ hl)
          have h5 : ∀ z ∈ slab (J l), F' ((Φ l).coord z) = F ((Φ l).coord z) := fun z hz =>
            h3 _ fun ⟨y', hy', h6⟩ => h.coord_ne hkl ((hJ l).2 hz) ((hJ k).2 hy') h6.symm
          refine ⟨(h5 y hy).trans (hFs l hl y hy).1,
            (hFs l hl y hy).2.congr_of_eventuallyEq ?_⟩
          filter_upwards [(Φ l).image_coord_mem_nhds he (hJ l).1 (hJ l).2 hy]
          rintro _ ⟨z, hz, rfl⟩
          exact h5 z hz
      · rw [h3 x (hx k (Finset.mem_insert_self k s)),
          hF0 x fun l hl => hx l (Finset.mem_insert_of_mem hl)]
  obtain ⟨F, h1, h2, h3⟩ := key Finset.univ
  exact ⟨F, h1, fun k => h2 k (Finset.mem_univ k), fun x hx => h3 x fun k _ => hx k⟩

/-- **One-forms on the manifold** with given coordinates on all ends. -/
theorem exists_form [Finite κ] (h : IsTorusTime τ Φ) (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) (hJ : ∀ k, IsOpen (J k) ∧ J k ⊆ Ioi 0)
    {b : κ → Fin 4 → Space 4 → ℍ[ℝ]} (hb : ∀ k i, ContDiffOn ℝ ∞ (b k i) (slab (J k)))
    (hbJ : ∀ k i, (Φ k).IsTwistedOn q (J k) (b k i))
    (hbre : ∀ k i, ∀ y ∈ slab (J k), (b k i y).re = 0) {B₀ : Fin 4 → M → ℍ[ℝ]}
    (hB₀ : ∀ i, IsTwisted q (B₀ i)) (hB₀re : ∀ i x, (B₀ i x).re = 0) :
    ∃ B : Fin 4 → M → ℍ[ℝ], (∀ i, IsTwisted q (B i)) ∧ (∀ i x, (B i x).re = 0) ∧
      (∀ k, ∀ y ∈ slab (J k), ∀ i, (Φ k).form he B i y = b k i y ∧
        ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i) ((Φ k).coord y)) ∧
      ∀ x, (∀ k, x ∉ (Φ k).coord '' slab (J k)) → ∀ i, B i x = B₀ i x := by
  set T : κ → Space 4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun k y => (Φ k).turn (torusCoord (Φ k).length y).2 with hT
  have hTs : ∀ k i j, ContDiff ℝ ∞ fun y => T k y i j := fun k i j =>
    ((Φ k).contDiff_turn i j).comp (contDiff_snd.comp (torusCoord (Φ k).length).contDiff)
  choose B h1 h2 h3 using fun j => h.exists_function he hJ
    (f := fun k y => ∑ i, T k y i j • b k i y)
    (fun k => ContDiffOn.sum fun i _ => (hTs k i j).contDiffOn.smul (hb k i))
    (fun k => ⟨fun y hy n => Finset.sum_congr rfl fun i _ => by
      rw [(hbJ k i).isSlicePeriodic y hy n, hT]
      simp only [((Φ k).turn_add ht he (hJ k).2 hy).1 n],
    fun g y hy => by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hbJ k i).add_step g y hy, hT]
      simp only [((Φ k).turn_add ht he (hJ k).2 hy).2 g, mul_smul_comm, smul_mul_assoc]⟩) (hB₀ j)
  refine ⟨B, h1, fun j x => ?_, fun k y hy i => ⟨?_, (h2 i k y hy).2⟩, fun x hx j => h3 j x hx⟩
  · by_cases hx : ∀ k, x ∉ (Φ k).coord '' slab (J k)
    · rw [h3 j x hx, hB₀re]
    · push Not at hx
      obtain ⟨k, y, hy, rfl⟩ := hx
      rw [(h2 j k y hy).1]
      exact Finset.sum_induction _ (fun z : ℍ[ℝ] => z.re = 0) (fun a b ha hb => by simp [ha, hb])
        rfl fun i _ => by simp [hbre k i y hy]
  · have h5 : T k y * (T k y).transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 ((Φ k).turn_mem _)).1
    have h6 : ∀ l, ∑ j, T k y i j * T k y l j = if i = l then 1 else 0 := fun l => by
      rw [← Matrix.one_apply, ← h5, Matrix.mul_apply]
      rfl
    rw [(Φ k).form_apply ((hJ k).2 hy)]
    simp only [(h2 _ k y hy).1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    rw [Finset.sum_congr rfl fun l _ => congrArg (· • b k l y) (h6 l)]
    simp

end IsTorusTime

end FurtherProofs.PropertyP
