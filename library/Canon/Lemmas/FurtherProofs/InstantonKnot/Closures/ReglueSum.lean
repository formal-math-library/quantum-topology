/-
Reglued 3-manifolds as sums with mapping tori.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MappingTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MarkedTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueExcision

/-!
# Regluing is a bundle sum

A marked manifold that is cut along its surface and glued again after a diffeomorphism `f` is joined
to the old one by a move: the mapping torus of `f` is put in, and that of the inverse of `f` makes a
product of it.  The mapping torus may have a label, a knot beside the surface.

## Main results

* `InstantonKnot.IsSmoothlyReglued.isBundleSum`
-/

open scoped Manifold ContDiff
open Set Topology Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {P : Set S} {e : S → ℂ} {η : Circle → S × ℝ}

/-- A label is moved by a diffeomorphism. -/
theorem IsLabel.comp (hη : IsLabel P e η) (hfP : ∀ p, f p ∈ P → p ∈ P) (hef : ∀ p, e (f p) = e p) :
    IsLabel P e fun z => (f (η z).1, (η z).2) := by
  have hF : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map f id : S × ℝ → _) :=
    f.contMDiff.prodMap contMDiff_id
  have hG : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map f.symm id : S × ℝ → _) := f.symm.contMDiff.prodMap contMDiff_id
  refine ⟨hF.comp hη.contMDiff, (f.injective.prodMap injective_id).comp hη.injective,
    fun t h0 => hη.mfderiv_ne_zero t ?_, fun z hz => hη.fst_notMem z (hfP _ hz), hη.snd_mem,
    by simpa only [hef] using hη.deriv_ne_zero⟩
  have h1 := mfderiv_comp_apply t (hG.mdifferentiable (by simp) _)
    (((hF.comp hη.contMDiff).comp contMDiff_circleExp).mdifferentiable (by simp) t) (1 : ℝ)
  have h2 : (Prod.map f.symm id ∘ (Prod.map f id ∘ η) ∘ Circle.exp) = fun s => η (Circle.exp s) :=
    funext fun s => Prod.ext (f.symm_apply_apply _) rfl
  rw [h2] at h1
  exact h1.trans ((congrArg _ h0).trans (map_zero _))

/-- **Regluing is a bundle sum.** -/
theorem IsSmoothlyReglued.isBundleSum [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S]
    {oS : Manifold.Orientation (𝓡 2) S} {A B : Marked} {u : S × ℝ → A.Y} {v : S × ℝ → B.Y}
    {Ψ : A.Y ≃ B.Y} {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 0 < g)
    (hA : A.genus = g) (hB : B.genus = g)
    (h : IsSmoothlyReglued A.orientation B.orientation u v f Ψ)
    (hu : (oS.prod Manifold3.realLine).Preserves A.orientation u) (hf : oS.Preserves oS f)
    (hdu : IsDual A.surface u) (hdv : IsDual B.surface v) (hP : u ⁻¹' A.curve = P ×ˢ univ)
    (hfP : ∀ p ∈ P, f p = p) (he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e)
    (hef : ∀ p, e (f p) = e p) (hη : IsLabel P e η)
    (hw : B.curve = Ψ '' A.curve ∪ v '' range η) (hgu : ∀ p t, A.grading (u (p, t)) = e p)
    (hgv : ∀ p t, B.grading (v (p, t)) = e p) (hgr : ∀ y ∉ range u, B.grading (Ψ y) = A.grading y)
    (hs0 : (∀ p, e p ≠ 1) ∨ (IsConnected {p | e p = 1} ∧
      (∀ p, e p = 1 → p ∉ P ∧ f p = p ∧ mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0) ∧
        Odd {z | e (η z).1 = 1}.ncard)) :
    A.IsBundleSum B := by
  have hA1 : ∀ p t, u (p, t) ∈ A.curve ↔ p ∈ P := fun p t => by
    rw [← mem_preimage, hP, mem_prod, and_iff_left (mem_univ _)]
  have hPc : A.curve ∩ {y | A.surface y = 1} = (fun p => u (p, 0)) '' P := by
    ext y
    refine ⟨fun ⟨hy, hy1⟩ => ?_, ?_⟩
    · obtain ⟨p, rfl⟩ := (hdu.eq_one_iff y).1 hy1
      exact ⟨p, (hA1 p 0).1 hy, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(hA1 p 0).2 hp, (hdu.eq_one_iff _).2 ⟨p, rfl⟩⟩
  have hPo : Odd P.ncard := by
    have h1 := A.odd_ncard
    rwa [hPc, ncard_image_of_injective] at h1
    exact fun p p' e => congrArg Prod.fst (h.isOpenEmbedding_source.injective e)
  have hPf : P.Finite := finite_of_ncard_ne_zero hPo.pos.ne'
  have hn : ∀ p, ‖e p‖ = 1 := fun p => hgu p 0 ▸ A.norm_grading _
  have hLη : range η ⊆ univ ×ˢ Ioo (1 / 4) (3 / 4) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨⟩, hη.snd_mem z⟩
  obtain ⟨C, q, hq, hC1, hC2, hC3, hC4, -⟩ :=
    exists_marked_of_diffeomorph hS hf hPf hPo hfP he hn hef (.inr ⟨η, hη, rfl⟩)
  have hfP' : ∀ p ∈ P, f.symm p = p := fun p hp => f.symm_apply_eq.2 (hfP p hp).symm
  have hef' : ∀ p, e (f.symm p) = e p := fun p => by rw [← hef, f.apply_symm_apply]
  obtain ⟨D, r, hr, hD1, hD2, hD3, hD4, -⟩ := exists_marked_of_diffeomorph hS hf.diffeomorph_symm
    hPf hPo hfP' he hn hef' (.inl rfl)
  have hη' : IsLabel P e fun z => (f.symm (η z).1, (η z).2) :=
    hη.comp (fun p hp => by rwa [← f.apply_symm_apply p, hfP _ hp]) hef'
  have hLη' : (range fun z => (f.symm (η z).1, (η z).2)) ⊆ univ ×ˢ Ioo (1 / 4) (3 / 4) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨⟩, hη.snd_mem z⟩
  obtain ⟨Q, s, hs, hQ1, hQ2, hQ3, hQ4, -⟩ := exists_marked_of_diffeomorph
    (f := .refl (𝓡 2) S ∞) hS (.id oS) hPf hPo (fun _ _ => rfl) he hn (fun _ => rfl)
    (.inr ⟨_, hη', rfl⟩)
  obtain ⟨a, Ψ', ha, had, ha0, has, hX, hΨ'⟩ := exists_isSmoothlyReglued_of_isMappingTorusMap hq hs
  rw [Diffeomorph.trans_refl] at hX
  obtain ⟨E, hE1, hE2, hE3, hE4, -, hE5⟩ :=
    h.exists_excision hS hu hdu hdv hP hfP hq hC1 hLη hC3 hw
  have ham : StrictMono a := strictMono_of_deriv_pos had
  obtain ⟨E', hE1', hE2', hE3', hE4', hE5', -⟩ := hX.exists_excision (L := ∅) hS
    (fun p => (hq.preserves _).comp (preserves_stretch (.id oS) (f := .refl _ _ _) ha had p)
      (hq.mdifferentiableAt _)
      ((isLocalDiffeomorph_stretch (.refl _ _ _) ha had p).mdifferentiableAt (by simp)))
    ((isDual_of_height hq C.contMDiff_surface.continuous hC1).stretch ha.continuous ham ha0)
    ((isDual_of_height hs Q.contMDiff_surface.continuous hQ1).stretch ha.continuous ham ha0)
    (P := P) (by
      ext ⟨p, t⟩
      have ht := abs_lt.1 (has t)
      rw [mem_preimage, hC3, apply_mem_image_iff hq hfP hLη p ⟨ht.1, by linarith⟩,
        or_iff_left fun hp => by linarith [(hLη hp).2.1]]
      simp)
    hfP' hr hD1 (empty_subset _) hD3 (by
      rw [image_empty, union_empty]
      ext b
      obtain ⟨x, rfl⟩ := Ψ'.surjective b
      obtain ⟨p, t, ht, rfl⟩ : ∃ p, ∃ t ∈ Ioc (-1 : ℝ) 0, q (p, t) = x :=
        let ⟨y, hy⟩ := (bijective_of_isMappingTorusMap hq).2 x
        ⟨y.1.1, y.1.2, y.2, hy⟩
      have ht' : t + 1 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Ψ'.injective.mem_set_image, hΨ' p t ht, ← hq.apply_apply_add_one,
        ← hs.apply_apply_add_one, hC3, hQ3, apply_mem_image_iff hq hfP hLη _ ht',
        apply_mem_image_iff hs (fun _ _ => rfl) hLη' _ ht']
      refine or_congr ⟨fun hp => (hfP p hp).symm ▸ hp, fun hp => f.injective (hfP _ hp) ▸ hp⟩
        (exists_congr fun z => ?_)
      rw [Prod.ext_iff, Prod.ext_iff]
      exact and_congr_left' f.symm_apply_eq)
  refine ⟨C, D, Q, E, E', hE1 ▸ hg, hE1 ▸ hA, hE1 ▸ hB, hE1'.trans hE1.symm, hE2, hE4,
    hE2'.trans hE3.symm, hE5' ⟨s, hs.isLocalDiffeomorph, fun p t => hs.apply_apply_add_one p t, ?_,
      hQ1⟩, hE5 hgu hC2 hgv hgr, isNull_of_isLabel hq hPf hfP hC2 hη hC3 hs0⟩
  convert hs.isPresentation.bijOn_Ico 0 using 1
  ext p
  simp

end FurtherProofs.InstantonKnot
