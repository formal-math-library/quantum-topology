/-
Spheres on the left carried to the walls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Criterion
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Walls
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Replace

/-!
# Permutations and the exchange

A diffeomorphism fixed on the right that carries spheres on the left, each crossed by its moved
oval, to the left walls carries these crossings.  This covers the permutations of the walls and
the exchange of a wall for the sphere over the segment between two holes, so both are invisible
once they are made the identity on the right.

## Main results

* `HandleCalculus.Calculus.carriesCrossings_of_permutesWalls`
* `HandleCalculus.Calculus.isInvisibleMap_of_permutesWalls`
* `HandleCalculus.Calculus.exists_invisible_exchange`
-/

noncomputable section

open Set Metric Function Filter
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)
open HandleCalculus.Cerf (IsTubes)
open HandleCalculus.HollowCut (bump)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The sphere in the coordinates of which the walls are charted. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {n k : ℕ} {c : Fin n → ℂ} {A : E4 ≃ₗᵢ[ℝ] E4} {α β m : ℝ → ℝ}
  {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {ψ : SphereThree → Y.carrier}

/-- No point of a column level lies over a centre. -/
theorem IsColumnLevel.secondCoord_ne_centre {σ : Fin n → ℝ × ℂ → Y.carrier}
    (h : IsColumnLevel k c Y j A ψ σ α β m) (y : Y.carrier) (i : Fin n) :
    secondCoord (j y) ≠ c i := fun e => by
  have hy : columnCut k c (j y) = 0 := h.isLevelCopy.2.2.1.subset (mem_range_self y)
  have hr : 0 < holeRadius k := (holeRadius_mem k).1
  have hlt : ‖secondCoord (j y) - c i‖ ^ 2 < holeRadius k ^ 2 / 4 := by
    rw [e, sub_self, norm_zero, zero_pow two_ne_zero]
    positivity
  rw [columnCut, h.cutData.cutFun_eq (hlt.le.trans (by nlinarith))] at hy
  have hb := HollowCut.one_lt_bump h.cutData.lt hlt
  have hn := pow_lt_pow_left₀ (h.cutData.norm_secondCoord_lt (p := j y) (i := i)
    (hlt.le.trans (by nlinarith))) (norm_nonneg _) two_ne_zero
  nlinarith [sq_nonneg (j y 0), sq_nonneg (j y 1)]

variable {Y₂ : ClosedOrientedManifold 3} {j₂ : Y₂.carrier → E4}
  {ψ₂ : SphereThree → Y₂.carrier} {σ : Fin k → ℝ × ℂ → Y.carrier}
  {σ₂ : Fin (k + k) → ℝ × ℂ → Y₂.carrier}
  (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m)
  (h₂ : IsColumnLevel k (pairCentre k) Y₂ j₂ A ψ₂ σ₂ α β m)

/-- The coordinates of the level of both columns are smooth. -/
theorem contMDiff_plane {M : ClosedOrientedManifold 3} {i : M.carrier → E4}
    (hi : ContMDiff (𝓡 3) (𝓡 4) ∞ i) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (planeHeight i) ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (planeAbscissa i) := by
  have hs := Kirby.DottedCircle.contDiff_secondCoord.contMDiff.comp hi
  exact ⟨Complex.imCLM.contDiff.contMDiff.comp hs, Complex.reCLM.contDiff.contMDiff.comp hs⟩

include h₂

/-- Near a point of a left wall the height alone says what lies on it. -/
theorem eventually_mem_leftWall {l : Fin k} {x : Y₂.carrier} (hx : x ∈ leftWall k j₂ l) :
    ∀ᶠ y in 𝓝 x, planeHeight j₂ y = rowHeight k l → y ∈ leftWall k j₂ l := by
  have hne : (secondCoord (j₂ x)).re ≠ -(1 / 8) := fun e =>
    h₂.secondCoord_ne_centre x (Fin.castAdd k l)
      (by rw [pairCentre, Fin.append_left]; exact Complex.ext e hx.1)
  filter_upwards [(isOpen_lt (Complex.continuous_re.comp
    (continuous_secondCoord_comp h₂.isLevelCopy.1.continuous)) continuous_const).mem_nhds
      (lt_of_le_of_ne hx.2 hne)] with y hy e
  exact ⟨e, le_of_lt hy⟩

/-- Near a point of a link wall the abscissa alone says what lies on it. -/
theorem eventually_mem_linkWall {i i' : Fin k} {x : Y₂.carrier} (hx : x ∈ linkWall k j₂ i i') :
    ∀ᶠ y in 𝓝 x, planeAbscissa j₂ y = -(1 / 8) → y ∈ linkWall k j₂ i i' := by
  have hne : ∀ l : Fin k, rowHeight k l ≠ (secondCoord (j₂ x)).im := fun l e =>
    h₂.secondCoord_ne_centre x (Fin.castAdd k l)
      (by rw [pairCentre, Fin.append_left]; exact Complex.ext hx.1 e.symm)
  have hc := Complex.continuous_im.comp
    (continuous_secondCoord_comp h₂.isLevelCopy.1.continuous)
  filter_upwards [((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).mem_nhds
    ⟨lt_of_le_of_ne hx.2.1 (hne i), lt_of_le_of_ne hx.2.2 (hne i').symm⟩] with y hy e
  exact ⟨e, hy.1.le, hy.2.le⟩

include h

/-- **Spheres carried to the walls carry their crossings.** -/
theorem carriesCrossings_of_image (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (π : Equiv.Perm (Fin k)) (P : Set (Fin k)) {b : Fin k → ℝ × ℂ → Y₂.carrier}
    (hbs : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (b l) ∧
      ∀ t w, b l (t + 2 * Real.pi, w) = b l (t, w))
    {g : Y₂.carrier → Y₂.carrier} (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g)
    (Xp : Fin k → ℂ → Prop) (hXp : ∀ l w, Xp l w → w.re < 0)
    (himage : ∀ l, φ '' {y | Xp l (secondCoord (j y))} = leftWall k j (π l))
    (f : Fin k → Y₂.carrier → ℝ) (hf : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (f l)) (a : Fin k → ℝ)
    (hfX : ∀ l x, Xp l (secondCoord (j₂ x)) → f l x = a l ∧
      ∀ᶠ y in 𝓝 x, f l y = a l → Xp l (secondCoord (j₂ y)))
    (hcross : ∀ l, CrossesOnceAt (f l) {y | Xp l (secondCoord (j₂ y))}
      fun t => g (b l (t, 0)))
    (hsep : ∀ l l', l ≠ l' → (l ∈ P ∨ l' ∉ P) → ∀ t, ¬ Xp l (secondCoord (j₂ (g (b l' (t, 0))))))
    (hfin : ∀ l l', ((range fun t => g (b l' (t, 0))) ∩
      {y | Xp l (secondCoord (j₂ y))}).Finite) :
    CarriesCrossings k j j₂ φ g b := by
  intro r φ₂ hrW hext
  have himg : ∀ l, φ₂ '' {y | Xp l (secondCoord (j₂ y))} = leftWall k j₂ (π l) := fun l => by
    refine image_eq_of_left h h₂ (φ := r ∘ φ) (φ₂ := φ₂) hext (hXp l)
      (P' := fun w => w.im = rowHeight k (π l) ∧ w.re ≤ -(1 / 8))
      (fun w hw => by linarith [hw.2]) ?_
    rw [image_comp, himage]
    exact hrW _
  refine ⟨⟨π, P, fun l => ?_, fun l l' hne hP t ht => ?_⟩, fun l' l => ?_⟩
  · rw [← himg l]
    exact (hcross l).map (hg.comp ((hbs l).1.comp
      (contMDiff_id.prodMk contMDiff_const : ContMDiff 𝓘(ℝ) _ ∞ fun t : ℝ => (t, (0 : ℂ))))) φ₂
      (hf l) (contMDiff_plane h₂.isLevelCopy.1).1 (fun x hx => (hfX l x hx).2)
      (fun x hx => (hfX l x hx).1)
      (fun x hx => ((himg l).subset (mem_image_of_mem φ₂ hx)).1)
      fun x hx => mfderiv_planeHeight_ne_zero h₂ ((himg l).subset (mem_image_of_mem φ₂ hx))
  · rw [← himg l] at ht
    obtain ⟨x, hx, e⟩ := ht
    obtain rfl : x = g (b l' (t, 0)) := φ₂.injective e
    exact hsep l l' hne hP t hx
  · refine ((hfin (π.symm l) l').image φ₂).subset ?_
    rintro _ ⟨⟨t, rfl⟩, ht⟩
    have e := himg (π.symm l)
    rw [π.apply_symm_apply] at e
    obtain ⟨x, hx, e'⟩ := e.symm.subset ht
    obtain rfl : x = g (b l' (t, 0)) := φ₂.injective e'
    exact ⟨_, ⟨⟨t, rfl⟩, hx⟩, rfl⟩

/-- **Permutations of the walls carry the crossings** of the ovals moved off the walls.  The ovals
have period `2π` and meet each its wall at one time in a period. -/
theorem carriesCrossings_of_permutesWalls (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (π : Equiv.Perm (Fin k)) (himage : ∀ l, φ '' leftWall k j l = leftWall k j (π l))
    {b : Fin k → ℝ × ℂ → Y₂.carrier} (hb : IsOvalSystem k A ψ₂ b)
    (hbs : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (b l) ∧
      ∀ t w, b l (t + 2 * Real.pi, w) = b l (t, w))
    {g : Y₂.carrier → Y₂.carrier}
    (hg : Canon.IsIsotopicToIdIn (𝓡 3) (⋃ l, leftWall k j₂ l)ᶜ g) :
    CarriesCrossings k j j₂ φ g b := by
  have hc := (crosses_ovals h₂ hb).1.congr (fun l => (hbs l).1.continuous)
    (U := {y | g =ᶠ[𝓝 y] id}) isOpen_setOfPred_eventually_nhds
    (fun l y hy => hg.eventually_eq_self fun hn => hn (mem_iUnion.2 ⟨l, hy⟩))
    hg.bijective.1 fun y hy => hy.eq_of_nhds
  refine carriesCrossings_of_image h h₂ φ π univ hbs hg.contMDiff
    (fun l w => w.im = rowHeight k l ∧ w.re ≤ -(1 / 8)) (fun l w hw => by linarith [hw.2])
    himage (fun _ => planeHeight j₂) (fun _ => (contMDiff_plane h₂.isLevelCopy.1).1)
    (rowHeight k) (fun l x hx => ⟨hx.1, eventually_mem_leftWall h₂ hx⟩) hc.1
    (fun l l' hne hP t => hc.2 l l' hne hP t) fun l l' => ?_
  rcases eq_or_ne l l' with rfl | hll
  · exact ((hc.1 l).subsingleton fun t => congrArg g ((hbs l).2 t 0)).finite
  · refine Set.Finite.subset finite_empty ?_
    rintro _ ⟨⟨t, rfl⟩, ht⟩
    exact hc.2 l l' hll (Or.inl trivial) t ht

omit h₂

/-- A diffeomorphism carrying spheres on the left to the walls is, after an isotopy off the walls,
the identity on the right and carries the same spheres to the walls. -/
theorem exists_fixed_carrying {W : Fin k → S2 × ℝ → Y.carrier} (hW : IsSphereFamily W)
    (hcore : ∀ l, core (W l) = leftWall k j l) (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hφ : Canon.IsOrientationPreserving Y.orientation Y.orientation φ)
    (π : Equiv.Perm (Fin k)) (X : Fin k → Set Y.carrier)
    (hX : ∀ l y, y ∈ X l → (secondCoord (j y)).re ≤ -(1 / 8))
    (himage : ∀ l, φ '' X l = leftWall k j (π l)) :
    ∃ R : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier, Canon.IsIsotopicToIdIn (𝓡 3) univ ⇑R ∧
      (∀ y, -(1 / 32) ≤ (secondCoord (j y)).re → (φ.trans R) y = y) ∧
      ∀ l, φ.trans R '' X l = leftWall k j (π l) := by
  have hKr : ∀ y, -(1 / 16) ≤ planeAbscissa j y →
      y ∉ ⋃ l, leftWall k j l ∧ φ y ∉ ⋃ l, leftWall k j l := fun y hy => by
    refine ⟨fun hm => ?_, fun hm => ?_⟩ <;> obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    · linarith [hl.2, show -(1 / 16) ≤ (secondCoord (j y)).re from hy]
    · obtain ⟨l, rfl⟩ := π.surjective l
      obtain ⟨x, hx, e⟩ := (himage l).symm.subset hl
      have := hX l x hx
      rw [φ.injective e] at this
      linarith [show -(1 / 16) ≤ (secondCoord (j y)).re from hy]
  have hc : IsPreconnected (⋃ l, leftWall k j l)ᶜ := by
    rw [← iUnion_congr hcore]
    exact hW.isPreconnected_compl
  obtain ⟨r, hr, hfix⟩ :=
    exists_fix_right h (isClosed_leftWalls h.isLevelCopy.1.continuous) hc φ hφ hKr
  obtain ⟨R, rfl⟩ := hr.exists_diffeomorph
  refine ⟨R, hr.mono (subset_univ _), hfix, fun l => ?_⟩
  rw [Diffeomorph.coe_trans, image_comp, himage]
  refine Subset.antisymm ?_ fun z hz => ⟨z, hz, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rwa [hr.apply_of_notMem fun hn => hn (mem_iUnion.2 ⟨_, hz⟩)]
  · exact hr.apply_of_notMem fun hn => hn (mem_iUnion.2 ⟨_, hz⟩)

include h₂

/-- **Diffeomorphisms permuting the walls are invisible.** -/
theorem isInvisibleMap_of_permutesWalls {W : Fin k → S2 × ℝ → Y.carrier} (hW : IsSphereFamily W)
    (hcore : ∀ l, core (W l) = leftWall k j l) (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hφ : Canon.IsOrientationPreserving Y.orientation Y.orientation φ)
    (hperm : PermutesSpheres W φ) : IsInvisibleMap h.gluing φ := by
  choose p hp using hperm
  simp only [hcore] at hp
  have hne : ∀ l, (leftWall k j l).Nonempty := fun l => by
    rw [← hcore]
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))
      (r := 1)).2 zero_le_one
    exact ⟨_, mem_range_self (⟨v, hv⟩ : S2)⟩
  have hp' : Injective p := fun l l' e => by
    by_contra hne'
    obtain ⟨y, hy⟩ := hne l
    have h1 : φ y ∈ φ '' leftWall k j l' := by
      rw [hp, ← e, ← hp]
      exact mem_image_of_mem _ hy
    obtain ⟨z, hz, ez⟩ := h1
    obtain rfl : z = y := φ.injective ez
    refine hne' ?_
    by_contra hll
    have := rowGap_le_abs_sub hll
    rw [← hy.1, hz.1, sub_self, abs_zero] at this
    linarith [(rowGap_mem k).1]
  let π : Equiv.Perm (Fin k) := Equiv.ofBijective p ⟨hp', Finite.surjective_of_injective hp'⟩
  obtain ⟨R, hR, hfix, himage⟩ := exists_fixed_carrying h hW hcore φ hφ π
    (fun l => leftWall k j l) (fun l y hy => hy.2) hp
  have hinv : IsInvisibleMap h.gluing (φ.trans R) :=
    isInvisibleMap_of_crosses h h₂ hW hcore _ hfix fun b g hb hg _ hbs =>
      carriesCrossings_of_permutesWalls h h₂ _ π himage hb hbs hg
  have hG := isMoveGroup_invisible h.gluing (hasTubeFramings_roundTube h.circles)
  have := hG.trans (φ.trans R) ⟨(hR.isOrientationPreserving _).comp hφ
      (R.contMDiff.mdifferentiable (by simp)) (φ.contMDiff.mdifferentiable (by simp)), hinv⟩
    R.symm (hG.symm _ (hG.of_isotopic R hR))
  rw [show (φ.trans R).trans R.symm = φ from Diffeomorph.ext fun y => R.symm_apply_apply _] at this
  exact this.2

/-- **One exchange of a wall for a link wall is invisible.** -/
theorem exists_invisible_exchange {W : Fin k → S2 × ℝ → Y.carrier} (hW : IsSphereFamily W)
    (hcore : ∀ l, core (W l) = leftWall k j l) {ι : Y.carrier → SphereThree}
    {e : Fin k × Bool → EuclideanSpace ℝ (Fin 3) → SphereThree}
    (hι : IsBallPicture Y.orientation W ι e) {i i' : Fin k} (hii' : (i' : ℕ) = i + 1)
    {cA : S2 × ℝ → Y.carrier} (hA : IsSphereChart cA) (hAc : core cA = linkWall k j i i')
    (hAd : ∀ l, Disjoint (core cA) (core (W l)))
    (hApre : IsPreconnected (core cA ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (W l))ᶜ) :
    ∃ g ∈ {φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier |
        Canon.IsOrientationPreserving Y.orientation Y.orientation φ ∧ IsInvisibleMap h.gluing φ},
      g '' core (W i) = core cA ∧ ∀ l, l ≠ i → g '' core (W l) = core (W l) := by
  obtain ⟨g₀, hg₀, hg₀i, hg₀l⟩ := exists_orientationPreserving_exchange hW hι i hA hAd hApre
  have hG := isMoveGroup_invisible h.gluing (hasTubeFramings_roundTube h.circles)
  refine ⟨g₀, ?_, hg₀i, hg₀l⟩
  suffices hs : g₀.symm ∈ {φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier |
      Canon.IsOrientationPreserving Y.orientation Y.orientation φ ∧
        IsInvisibleMap h.gluing φ} by
    have := hG.symm _ hs
    rwa [show g₀.symm.symm = g₀ from Diffeomorph.ext fun _ => rfl] at this
  let Xp : Fin k → ℂ → Prop := fun l w => if l = i then
    w.re = -(1 / 8) ∧ w.im ∈ Icc (rowHeight k i) (rowHeight k i')
    else w.im = rowHeight k l ∧ w.re ≤ -(1 / 8)
  have hXp : ∀ l w, Xp l w → w.re ≤ -(1 / 8) := fun l w hw => by
    simp only [Xp] at hw
    split at hw <;> linarith [hw.1, hw.2]
  have hXi : ∀ {Z : ClosedOrientedManifold 3} (z : Z.carrier → E4),
      {y | Xp i (secondCoord (z y))} = linkWall k z i i' := fun z => by
    simp only [Xp, if_true]; rfl
  have hXl : ∀ {Z : ClosedOrientedManifold 3} (z : Z.carrier → E4) {l : Fin k}, l ≠ i →
      {y | Xp l (secondCoord (z y))} = leftWall k z l := fun z l hl => by
    simp only [Xp, hl, if_false]; rfl
  have himg : ∀ l, g₀.symm '' {y | Xp l (secondCoord (j y))} =
      leftWall k j ((Equiv.refl (Fin k)) l) := fun l => by
    rw [Equiv.refl_apply]
    rcases eq_or_ne l i with rfl | hl
    · rw [hXi, ← hAc, ← hg₀i, ← image_comp, hcore,
        show ⇑g₀.symm ∘ ⇑g₀ = id from funext g₀.symm_apply_apply, image_id]
    · rw [hXl j hl, ← hcore]
      conv_lhs => rw [← hg₀l l hl]
      rw [← image_comp, show ⇑g₀.symm ∘ ⇑g₀ = id from funext g₀.symm_apply_apply, image_id]
  obtain ⟨R, hR, hfix, himage⟩ := exists_fixed_carrying h hW hcore g₀.symm hg₀.symm_diffeomorph
    (Equiv.refl _) (fun l => {y | Xp l (secondCoord (j y))}) (fun l y hy => hXp l _ hy) himg
  have hinv : IsInvisibleMap h.gluing (g₀.symm.trans R) := by
    refine isInvisibleMap_of_crosses h h₂ hW hcore _ hfix fun b g hb hg hlink hbs => ?_
    have hc := (crosses_ovals h₂ hb).1.congr (fun l => (hbs l).1.continuous)
      (U := {y | g =ᶠ[𝓝 y] id}) isOpen_setOfPred_eventually_nhds
      (fun l y hy => hg.eventually_eq_self fun hn => hn (mem_iUnion.2 ⟨l, hy⟩))
      hg.bijective.1 fun y hy => hy.eq_of_nhds
    refine carriesCrossings_of_image h h₂ _ (Equiv.refl _) ({i}ᶜ : Set (Fin k)) hbs hg.contMDiff
      Xp (fun l w hw => by linarith [hXp l w hw]) himage
      (fun l => if l = i then planeAbscissa j₂ else planeHeight j₂)
      (fun l => by
        have := contMDiff_plane h₂.isLevelCopy.1
        split <;> [exact this.2; exact this.1])
      (fun l => if l = i then -(1 / 8) else rowHeight k l) (fun l x hx => ?_) (fun l => ?_)
      (fun l l' hne hP t ht => ?_) fun l l' => ?_
    · rcases eq_or_ne l i with rfl | hl
      · simp only [Xp, if_true] at hx ⊢
        exact ⟨hx.1, eventually_mem_linkWall h₂ hx⟩
      · simp only [Xp, hl, if_false] at hx ⊢
        exact ⟨hx.1, eventually_mem_leftWall h₂ hx⟩
    · rcases eq_or_ne l i with rfl | hl
      · rw [hXi, if_pos rfl]
        exact (hlink l i' hii' l).1 (Or.inl rfl)
      · rw [hXl j₂ hl, if_neg hl]
        exact hc.1 l
    · have hl : l ≠ i := by
        rintro rfl
        rcases hP with hP | hP
        · exact hP rfl
        · exact hne (by simpa using hP : l' = l).symm
      exact hc.2 l l' hne (Or.inl trivial) t ((hXl j₂ hl).subset ht)
    · rcases eq_or_ne l i with rfl | hl
      · rw [hXi]
        by_cases hl' : l' = l ∨ l' = i'
        · exact (((hlink l i' hii' l').1 hl').subsingleton
            fun t => congrArg g ((hbs l').2 t 0)).finite
        · refine Set.Finite.subset finite_empty ?_
          rintro _ ⟨⟨t, rfl⟩, ht⟩
          simp only [not_or] at hl'
          exact (hlink l i' hii' l').2 hl'.1 hl'.2 t ht
      · rw [hXl j₂ hl]
        rcases eq_or_ne l l' with rfl | hll
        · exact ((hc.1 l).subsingleton fun t => congrArg g ((hbs l).2 t 0)).finite
        · refine Set.Finite.subset finite_empty ?_
          rintro _ ⟨⟨t, rfl⟩, ht⟩
          exact hc.2 l l' hll (Or.inl trivial) t ht
  have := hG.trans (g₀.symm.trans R) ⟨(hR.isOrientationPreserving _).comp hg₀.symm_diffeomorph
      (R.contMDiff.mdifferentiable (by simp)) (g₀.symm.contMDiff.mdifferentiable (by simp)), hinv⟩
    R.symm (hG.symm _ (hG.of_isotopic R hR))
  rwa [show (g₀.symm.trans R).trans R.symm = g₀.symm from
    Diffeomorph.ext fun y => R.symm_apply_apply _] at this

end HandleCalculus.Calculus

end
