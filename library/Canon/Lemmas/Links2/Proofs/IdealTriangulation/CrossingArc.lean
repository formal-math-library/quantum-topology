/-
Arcs through a face of an ideal triangulation of a marked surface.
-/
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.NormalLoop
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.LensArc
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.NormalSystem.Basic
import Canon.Published2.NormalCurve.Arcs

/-!
# Arcs through a face

`Canon.IdealTriangulation.IsCrossingArc f γ` says that `γ` is a simple immersed arc in the face `f`
of an ideal triangulation of a marked surface, from one side of the triangle to a different one.
The sides are told apart by the sectors of the triangle in which the arc starts and ends.  The
official `Published2.NormalCurve.IsFaceArc` lifts the arc to the triangle instead.

## Main results

* `Published2.Links.IdealTriangulation.isCrossingArc_iff`: the arcs are the official ones.
-/

open Filter Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.IdealTriangulation

open Surface (idealTriangle)

variable {M : Canon.MarkedSurface} {T : Canon.IdealTriangulation M} {f : Fin T.numFaces}
  {k : Fin 3} {p₀ : EuclideanSpace ℝ (Fin 2)}

/-- Near a point of an open side, the points of the open triangle lie in the sector of that side. -/
theorem eventually_mem_sector (hp₀ : p₀ ∈ Canon.stdTriangleSide k) :
    ∀ᶠ p in 𝓝[Canon.stdTriangleInterior] p₀, p ∈ Canon.stdTriangleSector k := by
  have h : Canon.stdTriangleCoord (k + 2) p₀ < Canon.stdTriangleCoord k p₀ ∧
      Canon.stdTriangleCoord (k + 2) p₀ < Canon.stdTriangleCoord (k + 1) p₀ := by
    rw [← Canon.sidePath_image] at hp₀
    obtain ⟨s, ⟨hs₀, hs₁⟩, rfl⟩ := hp₀
    simp only [Canon.stdTriangleCoord_sidePath]
    fin_cases k <;> simp [Fin.add_def] <;> constructor <;> linarith
  have hc := Canon.continuous_stdTriangleCoord
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt (hc (k + 2)) (hc k)).mem_nhds h.1),
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt (hc (k + 2)) (hc (k + 1))).mem_nhds h.2)] with p h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Points in the sector of a side converge to a point of that side when their images in the
surface converge to its image. -/
theorem tendsto_of_mem_sector (hp₀ : p₀ ∈ Canon.stdTriangleSide k) {l : Filter ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ∀ᶠ t in l, p t ∈ Canon.stdTriangleSector k)
    (hlim : Tendsto (fun t => T.face f (p t)) l (𝓝 (T.face f p₀))) : Tendsto p l (𝓝 p₀) := by
  refine tendsto_nhds.2 fun U hU hpU => ?_
  have hK : IsCompact (Canon.stdTriangleClosedSector k \ U) :=
    (Canon.isCompact_stdTriangleClosedSector k).diff hU
  have hcl := (hK.image_of_continuousOn ((T.face_continuousOn f).mono fun q hq => hq.1.1)).isClosed
  have hnot : T.face f p₀ ∉ T.face f '' (Canon.stdTriangleClosedSector k \ U) := by
    rintro ⟨q, ⟨hq, hqU⟩, e⟩
    have hin := (T.face_side f k).mapsTo hp₀
    obtain ⟨m, hm, -⟩ := T.exists_side_of_face_mem_inner hq.1 (e ▸ hin)
    obtain rfl := Canon.eq_of_mem_side_of_mem_closedSector hm hq
    exact hqU ((T.face_side f m).injOn hm hp₀ e ▸ hpU)
  filter_upwards [hp, hlim.eventually (hcl.isOpen_compl.mem_nhds hnot)] with t h1 h2
  by_contra h
  exact h2 ⟨p t, ⟨Canon.stdTriangleSector_subset_closedSector k h1, h⟩, rfl⟩

variable (T f) in
/-- **The arcs through a face are the official normal arcs.**  For every ideal triangulation `T` of
a marked surface, a curve in the punctured surface is an arc through the face `f` of `T` if and only
if it is an official normal arc in the same face of the same triangulation of the punctured surface.
-/
theorem isCrossingArc_iff (γ : ℝ → M.punctured) :
    T.IsCrossingArc f γ ↔ NormalCurve.IsFaceArc (𝓡∂ 2) (toOfficial T) f γ := by
  obtain ⟨E, hE, hEt, hEi, hEs, hEx, hEf⟩ := exists_faceEmbedding T f
  constructor
  · intro h
    refine ⟨h.contMDiffOn, h.velocity_ne, h.injOn, ?_⟩
    obtain ⟨g, hg, hgd⟩ := T.exists_faceInverse f
    obtain ⟨k, l, hkl, hk, hl, hks, hls⟩ := h.exists_sides
    obtain ⟨p₀, hp₀, e₀⟩ := (T.face_side f k).surjOn hk
    obtain ⟨p₁, hp₁, e₁⟩ := (T.face_side f l).surjOn hl
    -- the lift to the triangle
    let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
      if t = 0 then p₀ else if t = 1 then p₁ else g (γ t)
    have hp0 : p 0 = p₀ := if_pos rfl
    have hp1 : p 1 = p₁ := (if_neg one_ne_zero).trans (if_pos rfl)
    have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, p t = g (γ t) := fun t ht =>
      (if_neg ht.1.ne').trans (if_neg ht.2.ne)
    have hin : ∀ t ∈ Ioo (0 : ℝ) 1, p t ∈ Canon.stdTriangleInterior ∧ T.face f (p t) = γ t := by
      intro t ht
      obtain ⟨z, hz, e⟩ := h.mapsTo t ht
      rw [hpt t ht, ← e, hg hz]
      exact ⟨hz, rfl⟩
    have hface : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ Canon.stdTriangle ∧ T.face f (p t) = γ t := by
      intro t ht
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
      · exact hp0 ▸ ⟨Canon.stdTriangleSide_subset k hp₀, e₀⟩
      · exact hp1 ▸ ⟨Canon.stdTriangleSide_subset l hp₁, e₁⟩
      · exact ⟨Canon.stdTriangleInterior_subset (hin t ht).1, (hin t ht).2⟩
    have hγ : ContinuousOn (fun t => (γ t : M.carrier)) (Icc 0 1) :=
      continuous_subtype_val.comp_continuousOn h.contMDiffOn.continuousOn
    have hend : ∀ {t₀ : ℝ} {k : Fin 3} {q : EuclideanSpace ℝ (Fin 2)}, t₀ ∈ Icc (0 : ℝ) 1 →
        q ∈ Canon.stdTriangleSide k → T.face f q = γ t₀ → p t₀ = q →
        (∀ᶠ t in 𝓝[Ioo 0 1] t₀, (γ t : M.carrier) ∈ T.face f '' Canon.stdTriangleSector k) →
        Tendsto p (𝓝[Ioo 0 1] t₀) (𝓝 (p t₀)) := by
      intro t₀ k q ht₀ hq e hpq hsec
      rw [hpq]
      refine tendsto_of_mem_sector (T := T) (f := f) hq ?_ ?_
      · filter_upwards [hsec, self_mem_nhdsWithin] with t ⟨z, hz, e'⟩ ht
        rwa [(T.face_injOn f) (hin t ht).1 hz.1 ((hin t ht).2.trans e'.symm)]
      · rw [e]
        refine ((hγ t₀ ht₀).mono Ioo_subset_Icc_self).tendsto.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht using (hin t ht).2.symm
    have hIoo : ∀ {t₀ : ℝ}, t₀ ∈ Icc (0 : ℝ) 1 → ContinuousWithinAt p (Ioo 0 1) t₀ := by
      intro t₀ ht₀
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht₀ with rfl | rfl | ht
      · exact hend ht₀ hp₀ e₀ hp0 (nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one (α := ℝ)) ▸ hks)
      · exact hend ht₀ hp₁ e₁ hp1 (nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one (α := ℝ)) ▸ hls)
      · have hgc : ContinuousAt g (γ t₀) := (hin t₀ ht).2 ▸ (hgd _ (hin t₀ ht).1).continuousAt
        exact (hgc.comp_continuousWithinAt (f := fun t => (γ t : M.carrier))
          ((hγ t₀ ht₀).mono Ioo_subset_Icc_self)).congr hpt (hpt t₀ ht)
    have hsing : ∀ a t₀ : ℝ, ContinuousWithinAt p {a} t₀ := fun a t₀ => by
      rcases eq_or_ne t₀ a with rfl | hne
      · exact continuousWithinAt_singleton
      · exact continuousWithinAt_of_notMem_closure (by simpa using hne)
    have hpc : ContinuousOn p (Icc 0 1) := fun t₀ ht₀ => by
      rw [← Ioo_union_both zero_le_one, insert_eq]
      exact (hIoo ht₀).union ((hsing 0 t₀).union (hsing 1 t₀))
    -- in the ideal triangle
    have hlift : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x, E x = p t := fun t ht =>
      hEx _ (hface t ht).1 ((hface t ht).2 ▸ (γ t).2)
    obtain ⟨x₀, -⟩ := hlift 0 (left_mem_Icc.2 zero_le_one)
    have hlift' : ∀ t, ∃ x, t ∈ Icc (0 : ℝ) 1 → E x = p t := fun t => by
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · exact (hlift t ht).imp fun _ hx _ => hx
      · exact ⟨x₀, fun h => absurd h ht⟩
    choose η hη using hlift'
    refine ⟨k, l, η, hkl, hE.isInducing.continuousOn_iff.2 (hpc.congr hη), fun t ht => ?_,
      fun t ht => (hEi _).1 ?_, (hEs _ k).1 ?_, (hEs _ l).1 ?_⟩
    · exact Subtype.ext ((hEf _).trans (by rw [hη t ht, (hface t ht).2]))
    · exact hη t (Ioo_subset_Icc_self ht) ▸ (hin t ht).1
    · rwa [hη 0 (left_mem_Icc.2 zero_le_one), hp0]
    · rwa [hη 1 (right_mem_Icc.2 zero_le_one), hp1]
  · rintro ⟨h1, h2, hinj, k, l, η, hkl, hη, hmap, hpos, h0, h1'⟩
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, (γ t : M.carrier) = T.face f (E (η t)) := fun t ht => by
      rw [← hEf, hmap t ht]
    have hin : ∀ t ∈ Ioo (0 : ℝ) 1, E (η t) ∈ Canon.stdTriangleInterior := fun t ht =>
      (hEi _).2 (hpos t ht)
    have hsec : ∀ {t₀ : ℝ} {k : Fin 3}, t₀ ∈ Icc (0 : ℝ) 1 → (η t₀ : Fin 3 → ℝ) (k + 2) = 0 →
        ∀ᶠ t in 𝓝[Ioo 0 1] t₀, (γ t : M.carrier) ∈ T.face f '' Canon.stdTriangleSector k := by
      intro t₀ k ht₀ hk
      have hlim : Tendsto (fun t => E (η t)) (𝓝[Ioo 0 1] t₀)
          (𝓝[Canon.stdTriangleInterior] (E (η t₀))) := tendsto_nhdsWithin_iff.2
        ⟨(hE.continuous.comp_continuousOn hη t₀ ht₀).mono Ioo_subset_Icc_self,
          eventually_nhdsWithin_of_forall hin⟩
      filter_upwards [hlim.eventually (eventually_mem_sector ((hEs _ k).2 hk)),
        self_mem_nhdsWithin] with t ht htI
      exact hγ t (Ioo_subset_Icc_self htI) ▸ mem_image_of_mem _ ht
    have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    refine ⟨h1, h2, fun t ht => ?_, hinj, k, l, hkl, ?_, ?_, ?_, ?_⟩
    · exact hγ t (Ioo_subset_Icc_self ht) ▸ mem_image_of_mem _ (hin t ht)
    · exact hγ 0 h0I ▸ (T.face_side f k).mapsTo ((hEs _ k).2 h0)
    · exact hγ 1 h1I ▸ (T.face_side f l).mapsTo ((hEs _ l).2 h1')
    · exact nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one (α := ℝ)) ▸ hsec h0I h0
    · exact nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one (α := ℝ)) ▸ hsec h1I h1'

end Published2.Links.IdealTriangulation
