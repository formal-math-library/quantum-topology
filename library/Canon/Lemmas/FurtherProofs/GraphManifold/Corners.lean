/-
The corners of the full knot complex of a knot with large L-space surgeries.
-/
import Canon.Lemmas.FloerAnalysis.ALG.StaircaseHypothesis
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Corners of staircases

Let all the hooks `C{max(i, j - s) = 0}` of a full knot complex have one-dimensional homology.  Then
the corners `C{min(i, j - t) = 0}` have three-dimensional homology for the levels `t` strictly
between the lowest and the highest one, and one-dimensional homology for the others.

## Main results

* `GraphManifold.regionRank_Ici`: the upper part of a line.
* `GraphManifold.regionRank_min`: the corners.
* `GraphManifold.regionRank_max_of_transpose`: the hooks of a transposed complex are the corners.
-/

namespace FurtherProofs.GraphManifold

open Set Finsupp Module HeegaardFloer KnotFloer FloerAnalysis

universe u

variable {G : Type*} {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A : G → ℤ}
  (hD : D ∘ₗ D = 0)
  (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)

/-! ### Lines -/

section line

variable {L : Set (ℤ × ℤ)} (hL : L.OrdConnected) {c : ℤ × ℤ → ℤ} (hc : Monotone c)

/-- A part of a region with finitely many basis elements has finitely many. -/
instance finite_inter [Finite (regionBasis A L : Set (G × ℤ))] (S : Set (ℤ × ℤ)) :
    Finite (regionBasis A (L ∩ S) : Set (G × ℤ)) :=
  Finite.Set.subset (regionBasis A L) fun _ h => h.1

include hD hfil hL hc in
/-- Two adjacent intervals of levels. -/
theorem regionRank_levels_union [Finite (regionBasis A L : Set (G × ℤ))] {I J : Set ℤ}
    (hIJ : ∀ i ∈ I, ∀ j ∈ J, i < j) (hI : (I ∪ J).OrdConnected) :
    ∃ h : projection D (regionBasis A (L ∩ c ⁻¹' J)) (regionBasis A (L ∩ c ⁻¹' I)) ∘ₗ
          projection D (regionBasis A (L ∩ c ⁻¹' J)) (regionBasis A (L ∩ c ⁻¹' J)) =
        projection D (regionBasis A (L ∩ c ⁻¹' I)) (regionBasis A (L ∩ c ⁻¹' I)) ∘ₗ
          projection D (regionBasis A (L ∩ c ⁻¹' J)) (regionBasis A (L ∩ c ⁻¹' I)),
      regionRank D A (L ∩ c ⁻¹' (I ∪ J)) + 2 * finrank (ZMod 2) (LinearMap.range
          (homologyMap (projection D (regionBasis A (L ∩ c ⁻¹' J)) (regionBasis A (L ∩ c ⁻¹' I)))
            h)) = regionRank D A (L ∩ c ⁻¹' I) + regionRank D A (L ∩ c ⁻¹' J) := by
  refine regionRank_union hD hfil (by rw [preimage_union, inter_union_distrib_left])
    (disjoint_left.2 fun p h h' => (hIJ _ h.2 _ h'.2).false) (fun s hs q hq h => ?_)
    fun q hq s hs t h1 h2 h3 h4 => ?_
  · exact (hc (show q ≤ s from h)).not_gt (hIJ _ hs.2 _ hq.2)
  · have h5 : c t ∈ I ∪ J :=
      hI.out (Or.inl hs.2) (Or.inr hq.2)
        ⟨hc (show s ≤ t from ⟨h1, h2⟩), hc (show t ≤ q from ⟨h3, h4⟩)⟩
    have h6 : t ∈ L := hL.out hs.1 hq.1 ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact h5.imp (fun h => ⟨h6, h⟩) fun h => ⟨h6, h⟩

include hD hfil hL hc in
/-- **The upper part of a line** whose levels below `b` are acyclic. -/
theorem regionRank_Ici [Finite (regionBasis A L : Set (G × ℤ))] (h1 : regionRank D A L = 1)
    {a b : ℤ} (hab : a ≤ b) (hb : regionRank D A (L ∩ c ⁻¹' Iio b) = 0) :
    regionRank D A (L ∩ c ⁻¹' Ici a) = regionRank D A (L ∩ c ⁻¹' Iio a) + 1 := by
  have hle : ∀ {S Q : Set (G × ℤ)} [Finite S] (f : (Q →₀ ZMod 2) →ₗ[ZMod 2] (S →₀ ZMod 2))
      (hf : f ∘ₗ projection D Q Q = projection D S S ∘ₗ f),
      finrank (ZMod 2) (LinearMap.range (homologyMap f hf)) ≤
        finrank (ZMod 2) (differentialHomology (projection D S S)) := fun {S _} _ f hf => by
    have := finite_differentialHomology (projection D S S)
    exact Submodule.finrank_le _
  have e1 : Iio b = Iio a ∪ Ico a b := (Iio_union_Ico_eq_Iio hab).symm
  have e2 : Ici a = Ico a b ∪ Ici b := (Ico_union_Ici_eq_Ici hab).symm
  have e3 : (univ : Set ℤ) = Iio b ∪ Ici b := Iio_union_Ici.symm
  obtain ⟨f₁, h₁⟩ := regionRank_levels_union hD hfil hL hc (I := Iio a) (J := Ico a b)
    (fun i hi j hj => hi.trans_le hj.1) (e1 ▸ ordConnected_Iio)
  obtain ⟨f₂, h₂⟩ := regionRank_levels_union hD hfil hL hc (I := Ico a b) (J := Ici b)
    (fun i hi j hj => hi.2.trans_le hj) (e2 ▸ ordConnected_Ici)
  obtain ⟨f₃, h₃⟩ := regionRank_levels_union hD hfil hL hc (I := Iio b) (J := Ici b)
    (fun i hi j hj => hi.trans_le hj) (e3 ▸ ordConnected_univ)
  rw [← e1, hb] at h₁
  rw [← e2] at h₂
  rw [← e3, preimage_univ, inter_univ, h1, hb] at h₃
  have h₄ := finrank_range_add_le hD (S := regionBasis A (L ∩ c ⁻¹' Iio a))
    (disjoint_left.2 fun p h h' => (h.2.trans_le h'.2.1).false)
    (disjoint_left.2 fun p h h' => (h.2.2.trans_le h'.2).false)
    (disjoint_left.2 fun p h h' => ((h.2.trans_le hab).trans_le h'.2).false) f₂ f₁
    fun r hr s hs y hry hys => ?_
  · have h5 := hle _ f₁
    have h6 := hle _ f₃
    simp only [regionRank] at *
    omega
  · have h5 : (y.2, y.2 + A y.1) ∈ L :=
      hL.out hs.1 hr.1 ⟨hfil _ _ hys, hfil _ _ hry⟩
    rcases lt_or_ge (c (y.2, y.2 + A y.1)) a with h | h
    · exact Or.inl (Or.inl ⟨h5, h⟩)
    · rcases lt_or_ge (c (y.2, y.2 + A y.1)) b with h' | h'
      · exact Or.inl (Or.inr ⟨h5, h, h'⟩)
      · exact Or.inr ⟨h5, h'⟩

include hD hfil hL hc in
/-- The upper part of a line whose levels are acyclic from `a` on. -/
theorem regionRank_Ici_eq_zero [Finite (regionBasis A L : Set (G × ℤ))] {a : ℤ}
    (h : ∀ m ≥ a, regionRank D A (L ∩ c ⁻¹' {m}) = 0) : regionRank D A (L ∩ c ⁻¹' Ici a) = 0 := by
  obtain ⟨B, hB⟩ := (finite_range fun p : (regionBasis A L : Set (G × ℤ)) =>
    c ((p : G × ℤ).2, (p : G × ℤ).2 + A (p : G × ℤ).1)).bddAbove
  obtain ⟨n, hn⟩ : ∃ n : ℕ, B < a + n := ⟨(B + 1 - a).toNat, by omega⟩
  induction n generalizing a with
  | zero =>
    have : IsEmpty (regionBasis A (L ∩ c ⁻¹' Ici a) : Set (G × ℤ)) := ⟨fun p => by
      have h1 := hB ⟨⟨p, p.2.1⟩, rfl⟩
      have h2 : a ≤ c ((p : G × ℤ).2, (p : G × ℤ).2 + A (p : G × ℤ).1) := p.2.2
      simp only at h1
      omega⟩
    have := (homologyMk_surjective (projection D (regionBasis A (L ∩ c ⁻¹' Ici a))
      (regionBasis A (L ∩ c ⁻¹' Ici a)))).subsingleton
    exact finrank_zero_of_subsingleton
  | succ n ih =>
    have e : Ici a = {a} ∪ Ici (a + 1) := by ext; simp; omega
    obtain ⟨f, hf⟩ := regionRank_levels_union hD hfil hL hc (I := {a}) (J := Ici (a + 1))
      (fun i hi j hj => by simp at hi hj; omega) (e ▸ ordConnected_Ici)
    rw [← e, h a le_rfl, ih (a := a + 1) (fun m hm => h m (by omega)) (by omega)] at hf
    omega

end line

/-! ### Three parts -/

section parts

variable {P Q R T X Y : Set (G × ℤ)}

/-- The inclusion of a part after a block. -/
theorem projection_id_comp [Finite P]
    (h : ∀ q ∈ Q, ∀ t ∈ T, t ∉ P → D (single q 1) t = 0) :
    projection LinearMap.id P T ∘ₗ projection D Q P = projection D Q T := by
  classical
  have := Fintype.ofFinite P
  refine lhom_ext' fun q => LinearMap.ext_ring (Finsupp.ext fun t => ?_)
  simp only [LinearMap.comp_apply, lsingle_apply]
  rw [sum_projection_apply, projection_single_apply]
  by_cases ht : (t : G × ℤ) ∈ P
  · rw [Finset.sum_eq_single ⟨t, ht⟩ (fun p _ hp => ?_) (by simp)]
    · simp
    · have hne : (p : G × ℤ) ≠ t := fun h => hp (Subtype.ext h)
      simp [hne]
  · rw [h q q.2 t t.2 ht]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hne : (p : G × ℤ) ≠ t := fun h => ht (h ▸ p.2)
    simp [hne]

/-- A block after the inclusion of a part. -/
theorem projection_comp_id [Finite T] (hPT : P ⊆ T) :
    projection D T R ∘ₗ projection LinearMap.id P T = projection D P R := by
  classical
  have := Fintype.ofFinite T
  refine lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun r => ?_)
  simp only [LinearMap.comp_apply, lsingle_apply]
  rw [sum_projection_apply, projection_single_apply,
    Finset.sum_eq_single ⟨p, hPT p.2⟩ (fun t _ ht => ?_) (by simp)]
  · simp
  · have hne : (p : G × ℤ) ≠ t := fun h => ht (Subtype.ext h.symm)
    simp [hne]

/-- A map to the union of the parts `P` and `X` that only has entries in `P`, when the differential
leads from `X` to `P`. -/
theorem finrank_range_le_of_parts [Finite P] [Finite X] (hPX : Disjoint P X)
    (h1 : ∀ p ∈ P, ∀ x ∈ X, D (single p 1) x = 0) (h2 : ∀ y ∈ Y, ∀ x ∈ X, D (single y 1) x = 0)
    (hY : projection D Y (P ∪ X) ∘ₗ projection D Y Y =
      projection D (P ∪ X) (P ∪ X) ∘ₗ projection D Y (P ∪ X))
    (hYP : projection D Y P ∘ₗ projection D Y Y = projection D P P ∘ₗ projection D Y P)
    (hXP : projection D X P ∘ₗ projection D X X = projection D P P ∘ₗ projection D X P) :
    finrank (ZMod 2) (LinearMap.range (homologyMap (projection D Y (P ∪ X)) hY)) ≤
        finrank (ZMod 2) (LinearMap.range (homologyMap (projection D Y P) hYP)) ∧
      finrank (ZMod 2) (LinearMap.range (homologyMap (projection D Y (P ∪ X)) hY)) +
          finrank (ZMod 2) (LinearMap.range (homologyMap (projection D X P) hXP)) ≤
        finrank (ZMod 2) (differentialHomology (projection D P P)) := by
  classical
  have := Fintype.ofFinite P
  have := Fintype.ofFinite X
  have := finite_differentialHomology (projection D P P)
  have hj : projection LinearMap.id P (P ∪ X) ∘ₗ projection D P P =
      projection D (P ∪ X) (P ∪ X) ∘ₗ projection LinearMap.id P (P ∪ X) := by
    rw [projection_comp_id subset_union_left, projection_id_comp fun p hp t ht ht' =>
      h1 p hp t (ht.resolve_left ht')]
  have hfac : projection D Y (P ∪ X) = projection LinearMap.id P (P ∪ X) ∘ₗ projection D Y P :=
    (projection_id_comp fun y hy t ht ht' => h2 y hy t (ht.resolve_left ht')).symm
  have hmap : homologyMap (projection D Y (P ∪ X)) hY =
      homologyMap (projection LinearMap.id P (P ∪ X)) hj ∘ₗ homologyMap (projection D Y P) hYP := by
    rw [← homologyMap_comp hYP hj]
    congr 1
  have h0 : homologyMap (projection LinearMap.id P (P ∪ X)) hj ∘ₗ
      homologyMap (projection D X P) hXP = 0 := by
    rw [← homologyMap_comp hXP hj]
    refine homologyMap_eq_zero_of_homotopic _ (projection LinearMap.id X (P ∪ X)) ?_
    rw [projection_comp_id subset_union_right]
    refine lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun t => ?_)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, lsingle_apply, Finsupp.add_apply]
    rw [sum_projection_apply, sum_projection_apply, projection_single_apply]
    have hS : ∀ {S : Set (G × ℤ)} [Fintype S], ∑ p : S, D (single (x : G × ℤ) 1) p *
        LinearMap.id (R := ZMod 2) (single (p : G × ℤ) (1 : ZMod 2)) t =
          if (t : G × ℤ) ∈ S then D (single (x : G × ℤ) 1) t else 0 := fun {S} _ => by
      split_ifs with ht
      · rw [Finset.sum_eq_single ⟨t, ht⟩ (fun p _ hp => ?_) (by simp)]
        · simp
        · have hne : (p : G × ℤ) ≠ t := fun h => hp (Subtype.ext h)
          simp [hne]
      · refine Finset.sum_eq_zero fun p _ => ?_
        have hne : (p : G × ℤ) ≠ t := fun h => ht (h ▸ p.2)
        simp [hne]
    rw [hS, hS]
    rcases t.2 with ht | ht
    · rw [if_neg (disjoint_left.1 hPX ht), if_pos ht, add_zero]
    · rw [if_neg (disjoint_right.1 hPX ht), if_pos ht, CharTwo.add_self_eq_zero]
  have h3 := Submodule.finrank_mono (LinearMap.range_le_ker_iff.2 h0)
  have h4 := (homologyMap (projection LinearMap.id P (P ∪ X)) hj).finrank_range_add_finrank_ker
  have h5 := Submodule.finrank_mono (LinearMap.range_comp_le_range
    (homologyMap (projection D Y P) hYP) (homologyMap (projection LinearMap.id P (P ∪ X)) hj))
  rw [← hmap] at h5
  refine ⟨?_, by omega⟩
  rw [hmap, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

end parts

/-! ### Corners -/

section corners

variable (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))

include hU in
/-- A region and its translates have homologies of one dimension. -/
theorem regionRank_shift (S : Set (ℤ × ℤ)) [Finite (regionBasis A S : Set (G × ℤ))] (k : ℤ) :
    regionRank D A {p | (p.1 + k, p.2 + k) ∈ S} = regionRank D A S := by
  have hfin : ∀ k : ℤ, Finite (regionBasis A {p | (p.1 + k, p.2 + k) ∈ S} : Set (G × ℤ)) :=
    fun k => Finite.of_injective (β := (regionBasis A S : Set (G × ℤ)))
      (fun p => ⟨((p : G × ℤ).1, (p : G × ℤ).2 + k), by
        have h : ((p : G × ℤ).2 + k, (p : G × ℤ).2 + A (p : G × ℤ).1 + k) ∈ S := p.2
        rwa [add_right_comm] at h⟩) fun p q h => Subtype.ext (Prod.ext
          (Prod.ext_iff.1 (Subtype.ext_iff.1 h)).1
          (add_right_cancel (Prod.ext_iff.1 (Subtype.ext_iff.1 h)).2))
  have key : ∀ k : ℤ, regionRank D A {p | (p.1 + (k + 1), p.2 + (k + 1)) ∈ S} =
      regionRank D A {p | (p.1 + k, p.2 + k) ∈ S} := fun k => by
    have := hfin k
    rw [← regionRank_translate hU {p | (p.1 + k, p.2 + k) ∈ S}]
    simp only [mem_ofPred_eq, add_assoc, add_comm 1 k]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [key, ih]
  | pred k ih => rw [← ih, ← key, sub_add_cancel]

variable [Fintype G] (hA : ∀ s, regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1)
  {g : ℤ} (hg : 0 ≤ g)
  (h₀ : ∀ m < -g, regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} = 0)
  (h₁ : ∀ m ≥ g, regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} = 1)
  (h₂ : regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < g} = 0)
  (h₃ : regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < -g + 1} = 1)

include hD hfil hU hA hg h₀ h₁ h₂ h₃ in
/-- **The corners of a staircase.** -/
theorem regionRank_min (t : ℤ) :
    regionRank D A {p : ℤ × ℤ | min p.1 (p.2 - t) = 0} = if |t| < g then 3 else 1 := by
  have hfc : Finite (regionBasis A {p : ℤ × ℤ | p.1 = 0} : Set (G × ℤ)) :=
    finite_region fun x a b h1 h2 => h1.trans h2.symm
  have hfr : ∀ t, Finite (regionBasis A {p : ℤ × ℤ | p.2 = t} : Set (G × ℤ)) := fun t =>
    finite_region fun x a b (h1 : a + A x = t) (h2 : b + A x = t) => by omega
  obtain ⟨B, hB⟩ := (finite_range A).bddAbove
  obtain ⟨B', hB'⟩ := (finite_range A).bddBelow
  have hcol : regionRank D A {p : ℤ × ℤ | p.1 = 0} = 1 := by
    rw [← regionRank_max_of_le fun x => hB ⟨x, rfl⟩, hA]
  have hrow : ∀ t, regionRank D A {p : ℤ × ℤ | p.2 = t} = 1 := fun t => by
    have := hfr 0
    rw [← hA B', regionRank_max_of_ge hU fun x => hB' ⟨x, rfl⟩,
      ← regionRank_shift hU {p : ℤ × ℤ | p.2 = 0} (-t)]
    congr 1
    ext p
    simp only [mem_ofPred_eq]
    omega
  have hcc : {p : ℤ × ℤ | p.1 = 0}.OrdConnected := ⟨fun p hp q hq r hr => by
    have := hr.1.1; have := hr.2.1; simp only [mem_ofPred_eq] at *; omega⟩
  have hcr : ∀ t, {p : ℤ × ℤ | p.2 = t}.OrdConnected := fun t => ⟨fun p hp q hq r hr => by
    have := hr.1.2; have := hr.2.2; simp only [mem_ofPred_eq] at *; omega⟩
  have hset : ∀ t I, {p : ℤ × ℤ | p.2 = t} ∩ Prod.fst ⁻¹' I = {p | p.1 ∈ I ∧ p.2 = t} :=
    fun t I => inter_comm _ _
  -- points
  have hp : ∀ m, ∃ k, regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} + 2 * k =
      regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} +
        regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} := fun m => by
    have e : Iio m ∪ {m} = Iio (m + 1) := by ext; simp
    obtain ⟨f, hf⟩ := regionRank_levels_union hD hfil hcc monotone_snd (I := Iio m) (J := {m})
      (fun i hi j hj => hi.trans_eq hj.symm) (e ▸ ordConnected_Iio)
    rw [e] at hf
    exact ⟨_, hf⟩
  have hp1 := finrank_homology_point_le_one hD hfil hU hA
  -- upper parts of the column and the rows
  have c₁ : ∀ t ≤ g, regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ t ≤ p.2} =
      regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < t} + 1 := fun t ht =>
    regionRank_Ici hD hfil hcc monotone_snd hcol ht h₂
  have c₀ : ∀ t > g, regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ t ≤ p.2} = 0 := fun t ht =>
    regionRank_Ici_eq_zero hD hfil hcc monotone_snd fun m hm => by
      obtain ⟨k, hk⟩ := hp m
      have h4 := h₁ m (by omega)
      have h5 := h₁ (m - 1) (by omega)
      rw [sub_add_cancel] at h5
      have h6 := hp1 m
      show regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} = 0
      omega
  have r₁ : ∀ t ≥ -g, regionRank D A {p : ℤ × ℤ | 0 ≤ p.1 ∧ p.2 = t} =
      regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = t} + 1 := fun t ht => by
    have h : regionRank D A {p : ℤ × ℤ | p.1 < t + g ∧ p.2 = t} = 0 := by
      have := finite_row (A := A) (G := G) (-g)
      have h4 := regionRank_row_add_column_eq_one hD hfil hU hA (-g)
      rw [h₃, ← regionRank_shift hU {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = -g} (-g - t)] at h4
      convert (Nat.add_eq_right.1 h4 : _ = 0) using 2
      ext p
      simp only [mem_ofPred_eq]
      omega
    have h4 := regionRank_Ici hD hfil (hcr t) monotone_fst (hrow t) (a := 0) (b := t + g) (by omega)
      (by rw [hset]; exact h)
    rwa [hset, hset] at h4
  have r₀ : ∀ t < -g, regionRank D A {p : ℤ × ℤ | 0 ≤ p.1 ∧ p.2 = t} = 0 := fun t ht => by
    have h4 := regionRank_Ici_eq_zero hD hfil (hcr t) monotone_fst (a := 0) fun m hm => by
      have := finite_point (A := A) (G := G) 0 (t - m)
      obtain ⟨k, hk⟩ := hp (t - m)
      have h4 := h₀ (t - m) (by omega)
      have h5 := h₀ (t - m - 1) (by omega)
      rw [sub_add_cancel] at h5
      have h6 : regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = t - m} = 0 := by
        have h6 := hp1 (t - m)
        omega
      rw [hset, ← h6, ← regionRank_shift hU {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = t - m} (-m)]
      congr 1
      ext p
      simp only [mem_ofPred_eq, mem_singleton_iff]
      omega
    rwa [hset] at h4
  -- the corner is the union of an upper part of the column and one of the row
  have hf₁ : ∀ t, Finite (regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ t ≤ p.2} : Set (G × ℤ)) := fun t =>
    finite_region fun x a b h1 h2 => h1.1.trans h2.1.symm
  have hf₂ : ∀ i t, Finite (regionBasis A {p : ℤ × ℤ | i ≤ p.1 ∧ p.2 = t} : Set (G × ℤ)) :=
    fun i t => finite_region fun x a b h1 h2 => by
      have h1 : a + A x = t := h1.2
      have h2 : b + A x = t := h2.2
      omega
  have := hf₁ t
  have := hf₁ (t + 1)
  have := hf₂ 0 t
  have := hf₂ 1 t
  have := finite_point (A := A) (G := G) 0 t
  have hy : regionRank D A {p : ℤ × ℤ | 1 ≤ p.1 ∧ p.2 = t} =
      regionRank D A {p : ℤ × ℤ | 0 ≤ p.1 ∧ p.2 = t - 1} := by
    have := hf₂ 0 (t - 1)
    rw [← regionRank_shift hU {p : ℤ × ℤ | 0 ≤ p.1 ∧ p.2 = t - 1} (-1)]
    congr 1
    ext p
    simp only [mem_ofPred_eq]
    omega
  have hunion : ∀ {U S Q : Set (ℤ × ℤ)} [Finite (regionBasis A S : Set (G × ℤ))]
      [Finite (regionBasis A Q : Set (G × ℤ))], U = S ∪ Q →
      (∀ p, p ∈ S → p ∈ Q → False) → (∀ s ∈ S, ∀ q ∈ Q, ¬(q.1 ≤ s.1 ∧ q.2 ≤ s.2)) →
      (∀ q ∈ Q, ∀ s ∈ S, ∀ t : ℤ × ℤ, s.1 ≤ t.1 → s.2 ≤ t.2 → t.1 ≤ q.1 → t.2 ≤ q.2 →
        t ∈ S ∪ Q) → ∃ k, regionRank D A U + 2 * k = regionRank D A S + regionRank D A Q :=
    fun h1 h2 h3 h4 =>
      let ⟨_, h⟩ := regionRank_union hD hfil h1 (disjoint_left.2 fun p h h' => h2 p h h') h3 h4
      ⟨_, h⟩
  have hrc := regionRank_row_add_column_eq_one hD hfil hU hA
  rcases le_or_gt g t with h | h
  · rw [if_neg (by rw [abs_lt]; omega)]
    obtain ⟨k, hk⟩ := hunion (U := {p : ℤ × ℤ | min p.1 (p.2 - t) = 0})
      (S := {p : ℤ × ℤ | 0 ≤ p.1 ∧ p.2 = t}) (Q := {p : ℤ × ℤ | p.1 = 0 ∧ t + 1 ≤ p.2})
      (by ext p; simp only [mem_union, mem_ofPred_eq]; omega)
      (fun p h1 h2 => by simp only [mem_ofPred_eq] at h1 h2; omega)
      (fun s hs q hq => by simp only [mem_ofPred_eq] at hs hq; omega)
      (fun q hq s hs t _ _ _ _ => by simp only [mem_union, mem_ofPred_eq] at hs hq ⊢; omega)
    have h4 := r₁ t (by omega)
    have h5 := c₀ (t + 1) (by omega)
    have h6 := hrc t
    have h7 := h₁ t h
    omega
  rcases le_or_gt t (-g) with h' | h'
  · rw [if_neg (by rw [abs_lt]; omega)]
    obtain ⟨k, hk⟩ := hunion (U := {p : ℤ × ℤ | min p.1 (p.2 - t) = 0})
      (S := {p : ℤ × ℤ | p.1 = 0 ∧ t ≤ p.2}) (Q := {p : ℤ × ℤ | 1 ≤ p.1 ∧ p.2 = t})
      (by ext p; simp only [mem_union, mem_ofPred_eq]; omega)
      (fun p h1 h2 => by simp only [mem_ofPred_eq] at h1 h2; omega)
      (fun s hs q hq => by simp only [mem_ofPred_eq] at hs hq; omega)
      (fun q hq s hs t _ _ _ _ => by simp only [mem_union, mem_ofPred_eq] at hs hq ⊢; omega)
    have h4 := c₁ t (by omega)
    have h5 := r₀ (t - 1) (by omega)
    have h6 := h₀ (t - 1) (by omega)
    rw [sub_add_cancel] at h6
    omega
  rw [if_pos (abs_lt.2 ⟨h', h⟩)]
  have e : {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = t} ∪ {p : ℤ × ℤ | p.1 = 0 ∧ t + 1 ≤ p.2} =
      {p : ℤ × ℤ | p.1 = 0 ∧ t ≤ p.2} := by
    ext p; simp only [mem_union, mem_ofPred_eq]; omega
  have : Finite (regionBasis A ({p : ℤ × ℤ | p.1 = 0 ∧ p.2 = t} ∪
      {p : ℤ × ℤ | p.1 = 0 ∧ t + 1 ≤ p.2}) : Set (G × ℤ)) := e ▸ hf₁ t
  obtain ⟨fC, hC⟩ := regionRank_union hD hfil (U := {p : ℤ × ℤ | p.1 = 0 ∧ t ≤ p.2})
    (S := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = t}) (Q := {p : ℤ × ℤ | p.1 = 0 ∧ t + 1 ≤ p.2}) e.symm
    (disjoint_left.2 fun p h1 h2 => by simp only [mem_ofPred_eq] at h1 h2; omega)
    (fun s hs q hq => by simp only [mem_ofPred_eq] at hs hq; omega)
    (fun q hq s hs t _ _ _ _ => by simp only [mem_union, mem_ofPred_eq] at hs hq ⊢; omega)
  obtain ⟨fR, hR⟩ := regionRank_union hD hfil (U := {p : ℤ × ℤ | 0 ≤ p.1 ∧ p.2 = t})
    (S := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = t}) (Q := {p : ℤ × ℤ | 1 ≤ p.1 ∧ p.2 = t})
    (by ext p; simp only [mem_union, mem_ofPred_eq]; omega)
    (disjoint_left.2 fun p h1 h2 => by simp only [mem_ofPred_eq] at h1 h2; omega)
    (fun s hs q hq => by simp only [mem_ofPred_eq] at hs hq; omega)
    (fun q hq s hs t _ _ _ _ => by simp only [mem_union, mem_ofPred_eq] at hs hq ⊢; omega)
  obtain ⟨fD, hM⟩ := regionRank_union hD hfil (U := {p : ℤ × ℤ | min p.1 (p.2 - t) = 0})
    (S := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = t} ∪ {p : ℤ × ℤ | p.1 = 0 ∧ t + 1 ≤ p.2})
    (Q := {p : ℤ × ℤ | 1 ≤ p.1 ∧ p.2 = t})
    (by ext p; simp only [mem_union, mem_ofPred_eq]; omega)
    (disjoint_left.2 fun p h1 h2 => by simp only [mem_union, mem_ofPred_eq] at h1 h2; omega)
    (fun s hs q hq => by simp only [mem_union, mem_ofPred_eq] at hs hq; omega)
    (fun q hq s hs t _ _ _ _ => by simp only [mem_union, mem_ofPred_eq] at hs hq ⊢; omega)
  obtain ⟨k₁, k₂⟩ := finrank_range_le_of_parts (D := D)
    (P := regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = t})
    (X := regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ t + 1 ≤ p.2})
    (Y := regionBasis A {p : ℤ × ℤ | 1 ≤ p.1 ∧ p.2 = t})
    (disjoint_left.2 fun p h1 h2 => by
      have h1 : p.2 + A p.1 = t := h1.2
      have h2 : t + 1 ≤ p.2 + A p.1 := h2.2
      omega)
    (fun p hp x hx => by_contra fun h => by
      have h1 : p.2 + A p.1 = t := hp.2
      have h2 : t + 1 ≤ x.2 + A x.1 := hx.2
      have := hfil _ _ h
      omega)
    (fun y hy x hx => by_contra fun h => by
      have h1 : y.2 + A y.1 = t := hy.2
      have h2 : t + 1 ≤ x.2 + A x.1 := hx.2
      have := hfil _ _ h
      omega) fD fR fC
  change finrank (ZMod 2) (LinearMap.range (homologyMap _ fD)) ≤ _ at k₁
  change finrank (ZMod 2) (LinearMap.range (homologyMap _ fD)) + _ ≤ _ at k₂
  rw [show regionRank D A ({p : ℤ × ℤ | p.1 = 0 ∧ p.2 = t} ∪ {p : ℤ × ℤ | p.1 = 0 ∧ t + 1 ≤ p.2}) =
    regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ t ≤ p.2} from congrArg _ e] at hM
  have h4 := c₁ t (by omega)
  have h5 := c₁ (t + 1) (by omega)
  have h6 := r₁ t (by omega)
  have h7 := r₁ (t - 1) (by omega)
  have h8 := hrc t
  have h9 := hrc (t - 1)
  rw [sub_add_cancel] at h9
  have h10 := hp1 t
  simp only [regionRank] at *
  omega

end corners

/-! ### Transposed differentials -/

section transpose

/-- The homology of a transposed differential has the same dimension. -/
theorem finrank_homology_of_transpose {α β : Type u} [Finite α] (e : β ≃ α)
    {f : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2)} {g : (β →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)}
    (hf : f ∘ₗ f = 0) (hg : g ∘ₗ g = 0)
    (h : ∀ x y, g (single x 1) y = f (single (e y) 1) (e x)) :
    finrank (ZMod 2) (differentialHomology g) = finrank (ZMod 2) (differentialHomology f) := by
  classical
  have := Fintype.ofFinite α
  have : Fintype β := Fintype.ofEquiv α e.symm
  have hr : finrank (ZMod 2) (LinearMap.range g) = finrank (ZMod 2) (LinearMap.range f) := by
    have key : ∀ {γ : Type u} [Fintype γ] (u : (γ →₀ ZMod 2) →ₗ[ZMod 2] (γ →₀ ZMod 2)),
        finrank (ZMod 2) (LinearMap.range u) = (Matrix.of fun y x => u (single x 1) y).rank :=
      fun {γ} _ u => by
        rw [Matrix.rank_eq_finrank_range_toLin _ Finsupp.basisSingleOne Finsupp.basisSingleOne,
          show Matrix.of (fun y x => u (single x 1) y) =
            LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne u by
              ext y x; simp [LinearMap.toMatrix_apply], Matrix.toLin_toMatrix]
    rw [key, key, ← Matrix.rank_transpose,
      ← Matrix.rank_submatrix (Matrix.of fun y x => f (single x 1) y) e e]
    congr 1
    ext x y
    simp [h]
  have h1 := DifferentialModule.finrank_homology_add f hf
  have h2 := DifferentialModule.finrank_homology_add g hg
  rw [finrank_finsupp_self] at h1 h2
  rw [hr, Fintype.card_congr e, ← h1] at h2
  exact add_right_cancel h2

/-- **The hooks of a transposed complex are the corners.** -/
theorem regionRank_max_of_transpose {G G' : Type u} [Finite G] (σ : G' ≃ G)
    {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)}
    {D' : (G' × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G' × ℤ →₀ ZMod 2)} {A : G → ℤ} {A' : G' → ℤ}
    (hD : D ∘ₗ D = 0)
    (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
    (hD' : D' ∘ₗ D' = 0)
    (hfil' : ∀ p q, D' (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A' q.1 ≤ p.2 + A' p.1)
    (h : ∀ x y a b, D' (single (x, a) 1) (y, b) = D (single (σ y, -b) 1) (σ x, -a)) {c : ℤ}
    (hA : ∀ x, A' x = c - A (σ x)) (s : ℤ) :
    regionRank D' A' {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} =
      regionRank D A {p : ℤ × ℤ | min p.1 (p.2 - (c - s)) = 0} := by
  have : Finite (regionBasis A {p : ℤ × ℤ | min p.1 (p.2 - (c - s)) = 0} : Set (G × ℤ)) :=
    finite_region fun x a b (h1 : min a (a + A x - (c - s)) = 0)
      (h2 : min b (b + A x - (c - s)) = 0) => by omega
  let e : (regionBasis A' {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} : Set (G' × ℤ)) ≃
      (regionBasis A {p : ℤ × ℤ | min p.1 (p.2 - (c - s)) = 0} : Set (G × ℤ)) :=
    (σ.prodCongr (Equiv.neg ℤ)).subtypeEquiv fun p => by
      have := hA p.1
      show max p.2 (p.2 + A' p.1 - s) = 0 ↔ min (-p.2) (-p.2 + A (σ p.1) - (c - s)) = 0
      omega
  have : Finite (regionBasis A' {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} : Set (G' × ℤ)) :=
    Finite.of_equiv _ e.symm
  refine finrank_homology_of_transpose e
    (projection_comp_self hD fun p hp r hr y h1 h2 => ?_)
    (projection_comp_self hD' fun p hp r hr y h1 h2 => ?_) fun x y => ?_
  · have := hfil _ _ h1
    have := hfil _ _ h2
    simp only [regionBasis, mem_ofPred_eq] at hp hr ⊢
    omega
  · have := hfil' _ _ h1
    have := hfil' _ _ h2
    simp only [regionBasis, mem_ofPred_eq] at hp hr ⊢
    omega
  · rw [projection_single_apply, projection_single_apply]
    exact h _ _ _ _

end transpose

end FurtherProofs.GraphManifold
