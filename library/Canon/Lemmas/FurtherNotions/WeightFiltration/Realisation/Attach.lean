/-
Relative cohomology of a space with another one attached along a cofibred subset.
-/
import Canon.Lemmas.RelativeCohomology.CofibreSequence
import Canon.Lemmas.Topology.CofibredAttach

/-!
# Attaching a space along a cofibred subset

Let `B` be a subset of `Y` and `π : D → Y` a map such that `Y` is the quotient of the disjoint union
of `B` and `D`, where `π` is injective outside the cofibred subset `S = π⁻¹(B)` of `D`.  Then `π`
induces bijections `H^n(Y, B) → H^n(D, S)`.

## Main results

* `FurtherNotions.WeightFiltration.bijective_map_of_attach`: the bijection.
-/

open Topology unitInterval Set

universe u v w

namespace FurtherNotions.WeightFiltration

open AlgebraicTopology

variable (R : Type w) [CommRing R] (G : Type v) [AddCommGroup G] [Module R G]
  {D Y : Type u} [TopologicalSpace D] [TopologicalSpace Y]

/-- Outside the subset along which it is attached, a space is not changed. -/
theorem isHomeomorph_restrictPreimage_of_attach {S : Set D} {B : Set Y} (hB : IsClosed B)
    (π : C(D, Y)) (hq : IsQuotientMap (Sum.elim (Subtype.val : B → Y) π))
    (hπS : ∀ d, π d ∈ B ↔ d ∈ S) (hinj : ∀ d d', π d = π d' → d = d' ∨ (d ∈ S ∧ d' ∈ S)) :
    IsHomeomorph (Bᶜ.restrictPreimage π) := by
  have hinj' : ∀ d d', π d = π d' → π d ∉ B → d = d' := fun d d' h hd =>
    (hinj d d' h).resolve_right fun h' => hd ((hπS d).2 h'.1)
  refine ⟨π.continuous.restrictPreimage, ?_, ?_, ?_⟩
  · intro O hO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    refine isOpen_induced_iff.2 ⟨π '' (O' ∩ π ⁻¹' Bᶜ), ?_, ?_⟩
    · rw [← hq.isOpen_preimage, isOpen_sum_iff]
      constructor
      · convert isOpen_empty
        ext b
        simp only [mem_preimage, Sum.elim_inl, mem_image, mem_inter_iff, mem_compl_iff,
          mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro d ⟨-, hd⟩ h
        exact hd (h ▸ b.2)
      · convert hO'.inter (hB.isOpen_compl.preimage π.continuous)
        ext d
        constructor
        · rintro ⟨d', ⟨hd', hd''⟩, h⟩
          rw [← hinj' d' d h hd'']
          exact ⟨hd', hd''⟩
        · exact fun hd => ⟨d, hd, rfl⟩
    · ext ⟨y, hy⟩
      constructor
      · rintro ⟨d, ⟨hd, hd'⟩, h⟩
        exact ⟨⟨d, hd'⟩, hd, Subtype.ext h⟩
      · rintro ⟨⟨d, hd'⟩, hd, h⟩
        exact ⟨d, ⟨hd, hd'⟩, congrArg Subtype.val h⟩
  · rintro ⟨d, hd⟩ ⟨d', hd'⟩ h
    exact Subtype.ext (hinj' d d' (congrArg Subtype.val h) hd)
  · rintro ⟨y, hy⟩
    obtain ⟨b | d, h⟩ := hq.surjective y
    · exact absurd (h ▸ b.2) hy
    · exact ⟨⟨d, by rw [mem_preimage, show π d = y from h]; exact hy⟩, Subtype.ext h⟩

/-- **The relative homeomorphism of an attached space.** -/
theorem bijective_map_of_attach {S : Set D} (hS : Cofibred S) {B : Set Y}
    (π : C(D, Y)) (hq : IsQuotientMap (Sum.elim (Subtype.val : B → Y) π))
    (hπS : ∀ d, π d ∈ B ↔ d ∈ S) (hinj : ∀ d d', π d = π d' → d = d' ∨ (d ∈ S ∧ d' ∈ S)) (n : ℕ)
    (hm : MapsTo π S B) : Function.Bijective (relativeCohomology.map R G n π hm) := by
  have hScl : IsClosed S := hS.isClosed
  have hBcl : IsClosed B := by
    rw [← hq.isClosed_preimage, isClosed_sum_iff]
    refine ⟨?_, ?_⟩
    · convert isClosed_univ
      ext b
      simp
    · convert hScl
      ext d
      exact hπS d
  obtain ⟨u, h, h0, hfix, hu, hmem⟩ := hS
  -- the neighbourhood `V` of `S` and the neighbourhood `W` of `B`
  obtain ⟨V, hV⟩ : ∃ V : Set D, V = {x | u x < 1} := ⟨_, rfl⟩
  have hVo : IsOpen V := by
    rw [hV]
    exact isOpen_lt u.continuous continuous_const
  have hSV : S ⊆ V := fun x hx => by
    rw [hV]
    change u x < 1
    rw [(hu x).2 hx]
    exact zero_lt_one
  have hVmem : ∀ x ∈ V, h (x, 1) ∈ S := fun x hx => by
    rw [hV] at hx
    exact hmem x 1 hx
  obtain ⟨W, hW⟩ : ∃ W : Set Y, W = B ∪ π '' V := ⟨_, rfl⟩
  have hBW : B ⊆ W := hW ▸ subset_union_left
  have hπVW : MapsTo π V W := fun x hx => hW ▸ Or.inr ⟨x, hx, rfl⟩
  have hpre : π ⁻¹' W = V := by
    ext x
    refine ⟨fun hx => ?_, fun hx => hπVW hx⟩
    rw [hW] at hx
    rcases hx with hx | ⟨v, hv, hvx⟩
    · exact hSV ((hπS x).1 hx)
    · rcases hinj v x hvx with rfl | ⟨-, hx⟩
      · exact hv
      · exact hSV hx
  have hWo : IsOpen W := by
    rw [← hq.isOpen_preimage, isOpen_sum_iff]
    refine ⟨?_, ?_⟩
    · convert isOpen_univ
      ext b
      simpa using hBW b.2
    · convert hVo
      exact hpre
  have b₁ := relativeCohomology.bijective_map_of_isHomeomorph_restrictPreimage_of_eq R G π hBcl
    (by rwa [hWo.interior_eq]) (isHomeomorph_restrictPreimage_of_attach hBcl π hq hπS hinj) n hpre
    hπVW
  -- the deformations of `D` and of `Y`
  let H : C(I × D, D) := ⟨fun p => h (p.2, p.1), by fun_prop⟩
  let k : C(D, D) := ⟨fun x => h (x, 1), by fun_prop⟩
  have hkVS : MapsTo k V S := hVmem
  have hkSS : MapsTo k S S := fun x hx => by
    change h (x, 1) ∈ S
    rw [hfix x hx 1]
    exact hx
  have hidSV : MapsTo (ContinuousMap.id D) S V := hSV
  have hidSS : MapsTo (ContinuousMap.id D) S S := fun _ hx => hx
  have e₁ : relativeCohomology.map R G n (ContinuousMap.id D) hidSS =
      relativeCohomology.map R G n k hkSS :=
    relativeCohomology.map_eq_of_homotopy R G n hidSS hkSS H (fun x => h0 x) (fun x => rfl)
      (fun t x hx => by
        change h (x, t) ∈ S
        rw [hfix x hx t]
        exact hx)
  obtain ⟨K, hK⟩ := exists_lift_prod hq
    (⟨fun p => Sum.elim (fun p : B × I => (p.1 : Y)) (fun p : D × I => π (h p))
      (Homeomorph.sumProdDistrib p), by fun_prop⟩ : C((B ⊕ D) × I, Y)) (by
      rintro (b | d) (b' | d') t hzz
      · exact hzz
      · have hzz' : (b : Y) = π d' := hzz
        change (b : Y) = π (h (d', t))
        rw [hfix d' ((hπS d').1 (hzz' ▸ b.2)), hzz']
      · have hzz' : π d = (b' : Y) := hzz
        change π (h (d, t)) = (b' : Y)
        rw [hfix d ((hπS d).1 (hzz' ▸ b'.2)), hzz']
      · have hzz' : π d = π d' := hzz
        change π (h (d, t)) = π (h (d', t))
        rcases hinj d d' hzz' with e | ⟨hd, hd'⟩
        · rw [e]
        · rw [hfix d hd, hfix d' hd', hzz'])
  have hKB : ∀ b ∈ B, ∀ t, K (b, t) = b := fun b hb t => hK (Sum.inl ⟨b, hb⟩) t
  have hKπ : ∀ d t, K (π d, t) = π (h (d, t)) := fun d t => hK (Sum.inr d) t
  let k' : C(Y, Y) := ⟨fun y => K (y, 1), by fun_prop⟩
  have hk'W : MapsTo k' W B := by
    intro y hy
    rw [hW] at hy
    rcases hy with hy | ⟨v, hv, rfl⟩
    · change K (y, 1) ∈ B
      rwa [hKB y hy]
    · change K (π v, 1) ∈ B
      rw [hKπ]
      exact hm (hVmem v hv)
  have hk'B : MapsTo k' B B := hk'W.mono_left hBW
  have hidY : MapsTo (ContinuousMap.id Y) B W := hBW
  have hidYB : MapsTo (ContinuousMap.id Y) B B := fun _ hx => hx
  have e₂ : relativeCohomology.map R G n (ContinuousMap.id Y) hidYB =
      relativeCohomology.map R G n k' hk'B :=
    relativeCohomology.map_eq_of_homotopy R G n hidYB hk'B ⟨fun p => K (p.2, p.1), by fun_prop⟩
      (fun y => by
        change K (y, 0) = y
        obtain ⟨b | d, rfl⟩ := hq.surjective y
        · exact hKB b b.2 0
        · change K (π d, 0) = π d
          rw [hKπ, h0]) (fun y => rfl) (fun t y hy => by
        change K (y, t) ∈ B
        rwa [hKB y hy])
  -- the two squares
  have hkc : MapsTo (k'.comp π) V B := hk'W.comp hπVW
  have hck : MapsTo (π.comp k) V B := hm.comp hkVS
  have hsq : k'.comp π = π.comp k := ContinuousMap.ext fun x => hKπ x 1
  have hcid : MapsTo (π.comp (ContinuousMap.id D)) S W := hπVW.comp hidSV
  have hidc : MapsTo ((ContinuousMap.id Y).comp π) S W := hidY.comp hm
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    have h1 : relativeCohomology.map R G n (ContinuousMap.id Y) hidY
        (relativeCohomology.map R G n k' hk'W z) = z := by
      rw [relativeCohomology.map_map R G n k' (ContinuousMap.id Y) hk'W hidY z hk'B]
      change relativeCohomology.map R G n k' hk'B z = z
      rw [← e₂, relativeCohomology.map_id, LinearMap.id_apply]
    have h2 : relativeCohomology.map R G n π hπVW (relativeCohomology.map R G n k' hk'W z) =
        0 := by
      rw [relativeCohomology.map_map R G n k' π hk'W hπVW z hkc,
        relativeCohomology.map_congr R G n hkc hck hsq,
        ← relativeCohomology.map_map R G n π k hm hkVS z hck, hz, map_zero]
    rw [← h1, b₁.1 (h2.trans (map_zero _).symm), map_zero]
  · intro z
    obtain ⟨w, hw⟩ := b₁.2 (relativeCohomology.map R G n k hkVS z)
    refine ⟨relativeCohomology.map R G n (ContinuousMap.id Y) hidY w, ?_⟩
    rw [relativeCohomology.map_map R G n (ContinuousMap.id Y) π hidY hm w hidc,
      relativeCohomology.map_congr R G n hidc hcid (show (ContinuousMap.id Y).comp π =
        π.comp (ContinuousMap.id D) from rfl),
      ← relativeCohomology.map_map R G n π (ContinuousMap.id D) hπVW hidSV w hcid, hw,
      relativeCohomology.map_map R G n k (ContinuousMap.id D) hkVS hidSV z hkSS]
    change relativeCohomology.map R G n k hkSS z = z
    rw [← e₁, relativeCohomology.map_id, LinearMap.id_apply]

end FurtherNotions.WeightFiltration
