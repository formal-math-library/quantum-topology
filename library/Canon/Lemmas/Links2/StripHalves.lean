/-
The strip as a surface glued from its two halves.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Bigon
import Canon.Lemmas.Links2.SurfaceTangle.Diffeomorph
import Canon.Lemmas.Skein.BigonHalves
import Canon.Published2.SurfaceGluing

/-!
# The strip glued from its two halves

The middle line cuts the strip `[0, 1] × ℝ` into two strips.  As the pieces of a gluing are charted
over the half-plane, these two are copies of the strip with such charts.  They have the same stated
tangles as the strip itself.

## Main definitions

* `Published2.Links.StripHalves.proj`: the projection of the two halves to the strip.
* `Published2.Links.StripHalves.tangleEquiv`: the stated tangles of the strip, with its own charts
  and with charts over the half-plane.

## Main result

* `Published2.Links.StripHalves.isGluing`: the strip is glued from its two halves.
-/

noncomputable section

namespace Published2.Links.StripHalves

open FurtherTheory.CornerGeneration Skein Set
open scoped Manifold ContDiff

/-- The projection of the left half, the piece `0`, and of the right half, the piece `1`, to the
strip. -/
def proj (x : Σ _ : Fin 2, Bigon) : Icc (0 : ℝ) 1 × ℝ :=
  Bigon.IsCoproduct.half x.1 (bigonDiffeomorph.symm x.2)

/-- The points of the strip over `t`. -/
def line (t : ℝ) : Set FurtherTheory.CornerGeneration.Bigon :=
  {z | ((bigonDiffeomorph.symm z).1 : ℝ) = t}

/-- The lines over `0` and `1` are the boundary edges of the strip. -/
theorem exists_line_eq {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    ∃ x ∈ (𝓡∂ 2).boundary FurtherTheory.CornerGeneration.Bigon,
      line t = connectedComponentIn ((𝓡∂ 2).boundary _) x := by
  have h : (t, (0 : ℝ)) ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    (mem_boundary_strip_iff _).2 ht
  have hb := bigonDiffeomorph.image_boundary (by simp)
  refine ⟨bigonDiffeomorph (t, 0), hb ▸ mem_image_of_mem _ h, ?_⟩
  rw [← hb]
  refine Eq.trans ?_ (bigonDiffeomorph.toHomeomorph.image_connectedComponentIn h)
  rw [connectedComponentIn_boundary_strip h, Homeomorph.image_eq_preimage_symm]
  rfl

/-- The lines over `1` and `0` have the same image under the projections of the two halves. -/
theorem image_line : proj '' (Sigma.mk 0 '' line 1) = proj '' (Sigma.mk 1 '' line 0) := by
  have key : ∀ (i : Fin 2) (t : Icc (0 : ℝ) 1), proj '' (Sigma.mk i '' line t) =
      {w | (w.1 : ℝ) = ((t : ℝ) + (i : ℕ)) / 2} := fun i t => by
    rw [image_image]
    refine Subset.antisymm ?_ fun w hw => ⟨bigonDiffeomorph (t, w.2),
      congrArg (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) (bigonDiffeomorph.symm_apply_apply _), ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (Skein.Bigon.half_fst_snd i _).1.trans (by rw [show _ = (t : ℝ) from hz])
    · have h := Skein.Bigon.half_fst_snd i (t, w.2)
      show Bigon.IsCoproduct.half i (bigonDiffeomorph.symm (bigonDiffeomorph _)) = w
      rw [bigonDiffeomorph.symm_apply_apply]
      exact Prod.ext (Subtype.ext (h.1.trans hw.symm)) h.2
  have h := (key 0 1).trans ((congrArg _ ?_).trans (key 1 0).symm)
  · simpa using h
  · norm_num

/-- **The strip is glued from its two halves** along the middle line. -/
theorem isGluing : SurfaceGluing.IsGluing (fun _ : Fin 2 => bigonOrientation)
    Skein.Bigon.orientation (fun _ : Unit => Sigma.mk 0 '' line 1) (fun _ => Sigma.mk 1 '' line 0)
    proj where
  finite_pieces := inferInstance
  isPuncturedBordered _ := isPuncturedBordered_bigon
  left_edge _ := by
    obtain ⟨x, hx, h⟩ := exists_line_eq (t := 1) (.inr rfl)
    exact ⟨0, x, hx, congrArg _ h⟩
  right_edge _ := by
    obtain ⟨x, hx, h⟩ := exists_line_eq (t := 0) (.inl rfl)
    exact ⟨1, x, hx, congrArg _ h⟩
  injective := by
    have hne : (Sigma.mk 0 '' line 1 : Set (Σ _ : Fin 2, Bigon)) ≠ Sigma.mk 1 '' line 0 := by
      intro h
      obtain ⟨x, hx, hl⟩ := exists_line_eq (t := 1) (.inr rfl)
      obtain ⟨y, -, hy⟩ := h.subset (mem_image_of_mem (Sigma.mk 0)
        (hl ▸ mem_connectedComponentIn hx))
      cases hy
    rintro (_ | _) (_ | _) h
    exacts [rfl, (hne h).elim, (hne h.symm).elim, rfl]
  contMDiff i := (Skein.Bigon.contMDiff_half i).comp bigonDiffeomorph.symm.contMDiff
  preserves i := fun x => (Skein.Bigon.preserves_half i _).comp
    (preserves_bigonDiffeomorph.diffeomorph_symm x)
    ((Skein.Bigon.contMDiff_half i).mdifferentiable (by simp) _)
    (bigonDiffeomorph.symm.contMDiff.mdifferentiable (by simp) _)
  isQuotientMap := by
    refine .of_comp (f := fun x : Σ _ : Fin 2, Icc (0 : ℝ) 1 × ℝ => ⟨x.1, bigonDiffeomorph x.2⟩)
      (continuous_sigma fun i => continuous_sigmaMk.comp bigonDiffeomorph.continuous)
      (continuous_sigma fun i => (Skein.Bigon.contMDiff_half i).continuous.comp
        bigonDiffeomorph.symm.continuous) ?_
    convert Skein.Bigon.isCutFamily_half.1.1 using 1
    exact funext fun x => congrArg (Skein.Bigon.IsCoproduct.half x.1)
      (bigonDiffeomorph.symm_apply_apply x.2)
  image_eq _ := image_line
  eq_or_mem := by
    have key : ∀ {z w : Bigon}, proj ⟨0, z⟩ = proj ⟨1, w⟩ → z ∈ line 1 ∧ w ∈ line 0 :=
      fun {z w} h => by
        have h' : stripLeft (bigonDiffeomorph.symm z) = stripRight (bigonDiffeomorph.symm w) := by
          rw [← Skein.Bigon.half_zero_eq_stripLeft, ← Skein.Bigon.half_one_eq_stripRight]
          exact h
        exact ⟨((stripLeft_eq_stripRight_iff _ _).1 h').1,
          ((stripLeft_eq_stripRight_iff _ _).1 h').2.1⟩
    have inj : ∀ {i : Fin 2} {z w : Bigon}, proj ⟨i, z⟩ = proj ⟨i, w⟩ → z = w := fun {i z w} h =>
      bigonDiffeomorph.symm.injective ((Skein.Bigon.isClosedEmbedding_half i).injective h)
    rintro ⟨i, z⟩ ⟨k, w⟩ h
    fin_cases i <;> fin_cases k
    · exact .inl (congrArg _ (inj h))
    · exact .inr ⟨(), .inl ⟨mem_image_of_mem _ (key h).1, mem_image_of_mem _ (key h).2⟩⟩
    · exact .inr ⟨(), .inr ⟨mem_image_of_mem _ (key h.symm).2, mem_image_of_mem _ (key h.symm).1⟩⟩
    · exact .inl (congrArg _ (inj h))

variable {L : Type*}

/-- The stated tangles of the strip are the same for its own charts and for charts over the
half-plane. -/
def tangleEquiv : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L ≃
      StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary Bigon) L where
  toFun T := ⟨tangleImage bigonDiffeomorph T.1, by
    rw [← bigonDiffeomorph.image_boundary (by simp)]
    exact T.2.image_diffeomorph bigonDiffeomorph⟩
  invFun T := ⟨tangleImage bigonDiffeomorph.symm T.1, by
    rw [← bigonDiffeomorph.symm.image_boundary (by simp)]
    exact T.2.image_diffeomorph bigonDiffeomorph.symm⟩
  left_inv _ := Subtype.ext (Prod.ext ((image_image _ _ _).trans (image_id _))
    (funext fun _ => (image_image _ _ _).trans (image_id _)))
  right_inv _ := Subtype.ext (Prod.ext ((image_image _ _ _).trans (image_id _))
    (funext fun _ => (image_image _ _ _).trans (image_id _)))

/-- The bands of a tangle, with charts over the half-plane. -/
theorem mem_tangleEquiv_iff (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) (p : Bigon × ℝ) :
    p ∈ (tangleEquiv T).1.1 ↔ (bigonDiffeomorph.symm p.1, p.2) ∈ T.1.1 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq
  · exact fun h => ⟨_, h, rfl⟩

/-- The ends of a tangle, with charts over the half-plane. -/
theorem mem_tangleEquiv_ends_iff (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) (l : L) (p : Bigon × ℝ) :
    p ∈ (tangleEquiv T).1.2 l ↔ (bigonDiffeomorph.symm p.1, p.2) ∈ T.1.2 l := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq
  · exact fun h => ⟨_, h, rfl⟩

/-- The part of a tangle in one half of the strip, with charts over the half-plane. -/
theorem tangleEquiv_eq_preimage_proj_iff {L' : Type*} {i : Fin 2}
    {T₁ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L}
    {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L'} :
    (tangleEquiv T₁).1.1 = Prod.map (fun x => proj ⟨i, x⟩) id ⁻¹' T.1.1 ↔
      T₁.1.1 = Prod.map (Bigon.IsCoproduct.half i) id ⁻¹' T.1.1 := by
  rw [Set.ext_iff, Set.ext_iff]
  exact forall_congr' fun p => iff_congr (mem_tangleEquiv_iff _ p) Iff.rfl

end Published2.Links.StripHalves
