/-
Lemmas only: the layout of a layered two-sided interface is sampled outside a cube off the set.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Sampled
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.SignedLayoutCurve

/-!
# Signed interfaces are sampled

With the cubes of a two-sided set and all regions but that of one outer cube closed, the signed
layout is sampled: the curve is the boundary of the positive squares, every vertex off it has one
sign, every one on it two, and tongues run from the curve through each component of the interface.

## Main results

* `FloerLinks.Lattice.IsTwoSided.exists_isSampledAt_signedLayout`
-/

open Grid.Cubical Relation
open FloerLinks.Detection (outerFaces squareVertices SeesOneSign IsSoleFreeAt mem_outerFaces)

namespace FloerLinks.Lattice

variable {P : Finset Vertex} {σ : Square → Bool} {v : Vertex}

/-- The squares of the signed layout are its sheets. -/
theorem range_signedLayout :
    Set.range (fun t : (signedLayout P σ).squares => (t : Square)) =
      (↑(outerFaces P) : Set Square) :=
  Subtype.range_coe

/-- The side that a signed square shows to an octant. -/
theorem status_eq {o : Octant} {p : Plane} (he : IsExposed (↑(outerFaces P) : Set Square) v o p) :
    (o.side p == (octantFace v o p).negSide ((signedLayout P σ).orientation (octantFace v o p))) =
      (σ (octantFace v o p) == decide (octantCube v o ∈ P)) := by
  rw [Layout.negSide_orientation]
  have h := isNegFace_signedLayout_iff (σ := σ) he
  rw [IsNegFace, sheets_signedLayout, and_iff_right he] at h
  revert h
  cases (signedLayout P σ).neg (octantFace v o p) <;> cases o.side p <;>
    cases σ (octantFace v o p) <;> simp

/-- A vertex of one sign has a square between the only two sectors of one side. -/
theorem IsTwoSided.exists_isSoleFreeAt (h : IsTwoSided P) (t : (signedLayout P σ).squares)
    (hv : v ∈ squareVertices (t : Square))
    (huni : ∀ o o' p p', IsExposed (↑(outerFaces P) : Set Square) v o p →
      IsExposed (↑(outerFaces P) : Set Square) v o' p' →
        σ (octantFace v o p) = σ (octantFace v o' p')) :
    IsSoleFreeAt (fun t : (signedLayout P σ).squares => (t : Square))
      (fun t => (signedLayout P σ).orientation t) t v := by
  obtain ⟨o, hf, he, -⟩ := exists_face_of_mem t.2 hv true
  have hone : ∀ a, SeesOneSign (fun t : (signedLayout P σ).squares => (t : Square))
      (fun t => (signedLayout P σ).orientation t) v a := by
    intro a
    refine ⟨σ (octantFace v o (t : Square).plane) == decide (octantCube v a ∈ P),
      fun a' p r hs hr => ?_⟩
    rw [range_signedLayout] at hs
    simp only at hr ⊢
    have hea : IsExposed (↑(outerFaces P) : Set Square) v a' p := by
      rw [IsExposed, ← hr]
      exact Finset.mem_coe.2 r.2
    rw [hr, status_eq hea, huni a' o p _ hea he,
      decide_eq_decide.2 ((h.sameSector v a a').1 hs)]
  refine ⟨o, (t : Square).plane, hf.symm, hone o, hone _, fun a _ => ?_⟩
  rw [range_signedLayout]
  by_cases hm : octantCube v a ∈ P ↔ octantCube v o ∈ P
  · exact .inl ((h.sameSector v a o).2 hm)
  · refine .inr ((h.sameSector v a _).2 ?_)
    have := mem_iff_of_isExposed he
    tauto

/-- Where both signs are present no sector sees one side. -/
theorem IsTwoSided.not_seesOneSign (h : IsTwoSided P) {o₁ o₂ : Octant} {p₁ p₂ : Plane}
    (he₁ : IsExposed (↑(outerFaces P) : Set Square) v o₁ p₁)
    (he₂ : IsExposed (↑(outerFaces P) : Set Square) v o₂ p₂)
    (hne : σ (octantFace v o₁ p₁) ≠ σ (octantFace v o₂ p₂)) (o : Octant) :
    ¬SeesOneSign (fun t : (signedLayout P σ).squares => (t : Square))
      (fun t => (signedLayout P σ).orientation t) v o := by
  rintro ⟨b, hb⟩
  have key : ∀ {c : Octant} {p : Plane}, IsExposed (↑(outerFaces P) : Set Square) v c p →
      (σ (octantFace v c p) == decide (octantCube v o ∈ P)) = b := by
    intro c p hc
    obtain ⟨c', hf, he, hm⟩ := exists_face_of_mem (Finset.mem_coe.1 hc)
      (Detection.squareVertices_octantFace v c p) (decide (octantCube v o ∈ P))
    rw [FloerLinks.Lattice.plane_octantFace] at hf he
    have := hb c' p ⟨octantFace v c p, hc⟩ (by
      rw [range_signedLayout]
      exact (h.sameSector v o c').2 (decide_eq_decide.1 hm.symm)) hf.symm
    simp only at this
    rw [← hf, status_eq he, hm, hf] at this
    exact this
  have e := (key he₁).trans (key he₂).symm
  revert e hne
  cases σ (octantFace v o₁ p₁) <;> cases σ (octantFace v o₂ p₂) <;>
    cases decide (octantCube v o ∈ P) <;> simp

/-- **The signed layout is sampled.**  If every square is chained by common edges to one
of the other sign, it is sampled with all regions but that of an outer cube closed, along the
boundary curve of the positive squares. -/
theorem IsTwoSided.exists_isSampledAt_signedLayout (h : IsTwoSided P) (hσ : IsLayeredSign P σ)
    (hne : (outerFaces P).Nonempty)
    (hmixed : ∀ s ∈ outerFaces P, ∃ t ∈ outerFaces P, σ t ≠ σ s ∧ EdgeChained P s t)
    {c₀ : Vertex} (hc₀ : c₀ ∉ P) :
    ∃ (S : Finset Vertex) (next : Equiv.Perm Vertex), S.Nonempty ∧
      (∀ u w, interfaceChain P σ u w = curveChain S next u w) ∧
      (signedLayout P σ).IsSampledAt
        {c | ¬SameRegion (signedLayout P σ).sheets c₀ c} S next := by
  classical
  set L := signedLayout P σ with hL
  obtain ⟨S, next, hcurve, hchain, hS⟩ := h.exists_isCurve_interfaceChain hσ
  have hlev : ∀ s, L.level s = if σ s then 0 else 1 := fun _ => rfl
  have hval : ∀ (t : L.squares) u w, L.edgeValue t u w = signedValue P σ t u w := fun _ _ _ => rfl
  have hnz : ∀ {s : Square} {u w : Vertex}, signedValue P σ s u w ≠ 0 ↔ s.boundary u w ≠ 0 :=
    fun {s u w} => ⟨fun h' e => h' (by rw [signedValue, e, mul_zero]),
      fun hb => mul_ne_zero (Units.ne_zero _) hb⟩
  have huniform : ∀ w, w ∉ S → ∀ o o' p p', IsExposed (↑(outerFaces P) : Set Square) w o p →
      IsExposed (↑(outerFaces P) : Set Square) w o' p' →
        σ (octantFace w o p) = σ (octantFace w o' p') := fun w hw o o' p p' he he' => by
    by_contra hne
    exact hw ((hS w).2 (h.exists_interfaceChain_ne_zero hσ he he' hne))
  -- each square is within reach
  have hreach : ∀ t : L.squares, ∃ r u w, curveChain S next u w ≠ 0 ∧ L.edgeValue r u w ≠ 0 ∧
      ReflTransGen (L.Passes S next) r t := by
    intro t
    obtain ⟨y, hy, hyt, hty⟩ := hmixed t t.2
    have key : ∀ z, EdgeChained P (t : Square) z →
        (∃ r u w, curveChain S next u w ≠ 0 ∧ L.edgeValue r u w ≠ 0 ∧
          ReflTransGen (L.Passes S next) r t) ∨
        ∃ hz : z ∈ L.squares, σ z = σ t ∧ ReflTransGen (L.Passes S next) ⟨z, hz⟩ t := by
      intro z hz
      induction hz with
      | refl => exact .inr ⟨t.2, rfl, .refl⟩
      | @tail a b _ hab ih =>
        rcases ih with ih | ⟨ha, hσa, hpath⟩
        · exact .inl ih
        obtain ⟨hb, u, w, hau, hbu⟩ := hab
        by_cases hba : b = a
        · subst hba
          exact .inr ⟨ha, hσa, hpath⟩
        obtain ⟨x, hx, hxa, -, honly, hxv⟩ := h.exists_other_face σ ha hau
        obtain rfl : b = x := (honly b hb hbu).resolve_left hba
        have hc := h.interfaceChain_eq (σ := σ) ha hb hba hau hbu
        rw [hchain] at hc
        by_cases hσb : σ b = σ a
        · rw [if_pos hσb] at hc hxv
          refine .inr ⟨hb, hσb.trans hσa, .head ⟨u, w, hc, hnz.2 hbu, ?_, fun r hr => ?_⟩ hpath⟩
          · change signedValue P σ a u w = -signedValue P σ b u w
            omega
          · change signedValue P σ r u w = signedValue P σ b u w at hr
            have hrb : (r : Square).boundary u w ≠ 0 := hnz.1 (by rw [hr]; exact hnz.2 hbu)
            rcases honly r r.2 hrb with e | e
            · have := hnz.2 hau
              rw [e] at hr
              omega
            · exact Subtype.ext e
        · rw [if_neg hσb] at hc
          exact .inl ⟨⟨a, ha⟩, u, w, by rw [hc]; exact hnz.2 hau, hnz.2 hau, hpath⟩
    rcases key y hty with hr | ⟨_, hσy, -⟩
    · exact hr
    · exact absurd hσy hyt
  have hSne : S.Nonempty := by
    obtain ⟨s, hs⟩ := hne
    obtain ⟨r, u, w, hc, -⟩ := hreach ⟨s, hs⟩
    exact ⟨u, (hS u).2 ⟨w, by rwa [hchain]⟩⟩
  refine ⟨S, next, hSne, hchain, ⟨fun c c' hcc' hc hc' => hc (hc'.trans hcc'.symm), fun s => ?_,
    hcurve, fun u w => ?_, fun u w hc => ?_, fun u w t hc ht => ?_,
    fun u w r r' e _ hr hr' _ he her her' => ?_, fun t w hw hwS => ?_,
    fun w hw o p _ => ?_, hreach⟩⟩
  · -- one side of a square is in the set
    obtain ⟨up, hup⟩ : ∃ up, (s : Square).cubeOn up ∈ P := by
      by_contra hno
      push Not at hno
      exact mem_outerFaces.1 s.2 (iff_of_false (hno true) (hno false))
    exact ⟨up, fun hr => hc₀ ((mem_iff_of_sameRegion hr).2 hup)⟩
  · rw [← hchain, interfaceChain]
    refine Finset.sum_congr (Finset.filter_congr fun s _ => ?_) fun s _ => rfl
    rw [hlev]
    cases σ s <;> simp
  · rw [← hchain] at hc
    obtain ⟨s, hs, hσs, hb, -, e⟩ := h.exists_of_interfaceChain_ne_zero hc
    obtain ⟨s', hs', hne', hb', honly, hv'⟩ := h.exists_other_face σ hs hb
    have hdiff : σ s' ≠ σ s := fun hh => hc (by
      rw [h.interfaceChain_eq hs hs' hne' hb hb', if_pos hh])
    rw [if_neg hdiff] at hv'
    refine ⟨⟨s, hs⟩, ⟨s', hs'⟩, by simp [hlev, hσs], ?_, ?_, ?_, fun t ht => ?_⟩
    · rw [hlev]
      simp only [hσs] at hdiff
      simp [hdiff]
    · rw [← hchain, e]
      rfl
    · rw [← hchain, e, ← hv']
      rfl
    · rcases honly t t.2 (hnz.1 (hval t u w ▸ ht)) with e' | e'
      exacts [.inl (Subtype.ext e'), .inr (Subtype.ext e')]
  · have hb : (t : Square).boundary u w ≠ 0 := hnz.1 (hval t u w ▸ ht)
    obtain ⟨s', hs', hne', hb', honly, hv'⟩ := h.exists_other_face σ t.2 hb
    have hsame : σ s' = σ (t : Square) := by
      by_contra hh
      rw [← hchain, h.interfaceChain_eq t.2 hs' hne' hb hb', if_neg hh] at hc
      exact hnz.2 hb hc
    rw [if_pos hsame] at hv'
    refine ⟨t, ⟨s', hs'⟩, by rw [hlev, hlev, hsame], ht, hv', fun e he het hes => ?_⟩
    rcases honly e e.2 (hnz.1 (hval e u w ▸ he)) with e' | e'
    exacts [absurd (Subtype.ext e') het, absurd (Subtype.ext e') hes]
  · exfalso
    obtain ⟨x, hx, -, -, honly, -⟩ := h.exists_other_face σ r.2 (hnz.1 (hval r u w ▸ hr))
    have hmem : ∀ y : L.squares, L.edgeValue y u w ≠ 0 → (y : Square) = r ∨ (y : Square) = x :=
      fun y hy => honly y y.2 (hnz.1 (hval y u w ▸ hy))
    rcases hmem e he with q | q
    · exact her (Subtype.ext q)
    rcases hmem r' (hr'.trans_ne (neg_ne_zero.2 hr)) with q' | q'
    · obtain rfl : r' = r := Subtype.ext q'
      omega
    · exact her' (Subtype.ext (q.trans q'.symm))
  · exact ⟨t, h.exists_isSoleFreeAt t hw (huniform w hwS)⟩
  · obtain ⟨x, hx⟩ := (hS w).1 hw
    obtain ⟨o₁, p₁, o₂, p₂, he₁, he₂, hne₁⟩ : ∃ o₁ p₁ o₂ p₂,
        IsExposed (↑(outerFaces P) : Set Square) w o₁ p₁ ∧
        IsExposed (↑(outerFaces P) : Set Square) w o₂ p₂ ∧
          σ (octantFace w o₁ p₁) ≠ σ (octantFace w o₂ p₂) := by
      by_contra hno
      push Not at hno
      exact hx (h.interfaceChain_eq_zero_of_uniform
        (fun o o' p p' he he' => hno o p o' p' he he') x)
    exact h.not_seesOneSign he₁ he₂ hne₁ o

end FloerLinks.Lattice
