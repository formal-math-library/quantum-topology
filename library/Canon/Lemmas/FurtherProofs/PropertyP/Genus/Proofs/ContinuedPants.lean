/-
Two products of pants and a surface in a twisted space, continued along their ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ContinuedPart
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinedPants
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.FilledEdge
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Proofs.QuietSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderUnion

/-!
# Products of pants and a surface, continued along their ends

A twisted space contains two copies of the product of pants and a surface, up to some time on the
ends.  Cylinders begin at these ends, and those at one and at infinity lead from one copy to the
other.  Then the copies are continued to the ends of the cylinders.

## Main result

* `FurtherProofs.PropertyP.exists_isJoinedPants`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] [Nonempty R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {hn : IsStableFrame 𝓘(ℝ, ℂ) n u}
  {Y : TwistedSpace} {κ : ℤˣ → (pantsHalf α hn).toPiece → Y.toPiece} {r Λ : ℝ}
  {Ξ : ℤˣ → ∀ l : Fin 3, ℝ × (circleProductRoots α l).Cover → Y.toPiece}

/-- **Two copies of the product of the pants and a surface are continued along their ends**, until
those at one and at infinity are joined. -/
theorem exists_isJoinedPants (hΛ : 1 < Λ) (hr : 1 ≤ r)
    (hκ : ∀ s, (pantsHalf α hn).IsInside r (κ s))
    (hΞ : ∀ s l, IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo 0 Λ) (Ξ s l))
    (hΞκ : ∀ s l t y, 0 < t → t < 1 →
      Ξ s l (t, y) = κ s ((pantsHalf α hn).neck (t, endInclusion α l y)))
    -- the ends `l ≠ 0` are joined
    (hrefl : ∀ l ≠ 0, ∀ y : (circleProductRoots α l).Cover, ∃ y' : (circleProductRoots α l).Cover,
      ((circleProductRoots α l).proj y') = (((circleProductRoots α l).proj y).1⁻¹,
        ((circleProductRoots α l).proj y).2) ∧
      ∀ t ∈ Ioo 0 Λ, Ξ (-1) l (Λ - t, y') = Ξ 1 l (t, y))
    -- all else is disjoint
    (hne : ∀ s l s' l' t t' y y', t ∈ Ioo 0 Λ → t' ∈ Ioo 0 Λ → Ξ s l (t, y) = Ξ s' l' (t', y') →
      l = l' ∧ (l = 0 → s = s'))
    (hκΞ : ∀ s s' l x t y, (pantsHalf α hn).neckTime x ≤ 0 → t ∈ Ioo 0 Λ → κ s x ≠ Ξ s' l (t, y))
    (hκκ : ∀ x x', (pantsHalf α hn).neckTime x ≤ 0 → (pantsHalf α hn).neckTime x' ≤ 0 →
      κ 1 x ≠ κ (-1) x')
    -- the rest
    {Z : Piece (Fin 2 → ℤˣ) pairTwist} (hZ : Z.IsConnected) {ζ : Z → Y.toPiece}
    (hζ : Piece.IsPart ζ) (hζκ : ∀ s x, (pantsHalf α hn).neckTime x ≤ 0 → κ s x ∉ range ζ)
    (hζΞ : ∀ s l t y, t ∈ Ioo 0 Λ → (Ξ s l (t, y) ∈ range ζ ↔ l = 0))
    (hrest : ∀ p ∉ range ζ, (∃ s x, (pantsHalf α hn).neckTime x < 1 ∧ κ s x = p) ∨
      ∃ s l t y, t ∈ Ioo 0 Λ ∧ Ξ s l (t, y) = p) :
    ∃ ψ : ℤˣ → pantsPiece α hn → Y.toPiece, IsJoinedPants hn Y ψ Λ ∧
      ∀ s l t y, t ∈ Ioo 0 Λ →
        ψ s ((pantsHalf α hn).neck (t, endInclusion α l y)) = Ξ s l (t, y) := by
  have h1 (s : ℤˣ) : ∃ ψ : (pantsHalf α hn).toPiece → Y.toPiece,
      Piece.IsPartOn ψ {x | (pantsHalf α hn).neckTime x < Λ} ∧
      (∀ x, (pantsHalf α hn).neckTime x < 1 → ψ x = κ s x) ∧
      ∀ l t y, t ∈ Ioo 0 Λ → ψ ((pantsHalf α hn).neck (t, endInclusion α l y)) = Ξ s l (t, y) := by
    obtain ⟨Ψ, hΨ, hΨl⟩ := IsCylinderMap.exists_sigma (φ := endInclusion α)
      (fun l => (isFrameEmbedding_endInclusion (n := n) (u := u) α l).isLocalDiffeomorph)
      (fun l => (isFrameEmbedding_endInclusion (n := n) (u := u) α l).map_smul)
      bijective_endInclusion isOpen_Ioo (hΞ s) fun l l' p p' hp hp' h =>
        (hne s l s l' p.1 p'.1 p.2 p'.2 hp hp' h).1
    have h2 (y : (endRoots α).Cover) : ∃ l z, endInclusion α l z = y := by
      obtain ⟨⟨l, z⟩, hz⟩ := bijective_endInclusion.2 y
      exact ⟨l, z, hz⟩
    obtain ⟨ψ, hψ, hψ1, hψ2⟩ := TwistedHalf.exists_isPartOn_neck one_pos
      ((hκ s).isPartOn.mono (isOpen_lt (pantsHalf α hn).isNeckTimeFunction.contMDiff.continuous
        continuous_const) (fun g x hx => ((pantsHalf α hn).isNeckTimeFunction.smul g x).trans_lt hx)
        fun x hx => lt_of_lt_of_le hx hr) hΨ
      (fun t y ht ht1 => by
        obtain ⟨l, y, rfl⟩ := h2 y
        rw [hΨl, hΞκ s l t y ht ht1]) (fun x t y hx ht htΛ => by
        obtain ⟨l, y, rfl⟩ := h2 y
        rw [hΨl]
        exact hκΞ s s l x t y hx ⟨one_pos.trans_le ht, htΛ⟩) hΛ.le
    exact ⟨ψ, hψ, hψ1, fun l t y ht => (hψ2 t _ ht.1 ht.2).trans (hΨl l t y)⟩
  choose ψ hψ hψκ hψΞ using h1
  -- the neck and the projection to the pants
  have hneck {l : Fin 3} {t : ℝ} (ht : 0 < t) (y : (circleProductRoots α l).Cover) :
      pantsProj ((pantsHalf α hn).neck (t, endInclusion α l y)) = productEnd l
        (t, ((circleProductRoots α l).proj y).1, ((circleProductRoots α l).proj y).2) := by
    rw [pantsHalf_neck]
    exact congrArg PantsProduct.proj (RootData.proj_liftTube (pantsRoots_pantsTube α) ht)
  have htime {l : Fin 3} {t : ℝ} {v : Circle} {r : R} {x : pantsPiece α hn} (ht : 0 < t)
      (hx : pantsProj x = productEnd l (t, v, r)) : (pantsHalf α hn).neckTime x = t :=
    (congrArg (fun w : pants × R => pantsTime w.1) hx).trans (pantsTime_pantsEnd l (p := (t, v)) ht)
  have hex (x : pantsPiece α hn) (hx : 0 < (pantsHalf α hn).neckTime x) :
      ∃ l, ∃ y : (circleProductRoots α l).Cover,
        (pantsHalf α hn).neck ((pantsHalf α hn).neckTime x, endInclusion α l y) = x := by
    obtain ⟨y, hy⟩ := (pantsHalf α hn).isProductEnd.isNeckEnd.exists_eq x hx
    obtain ⟨⟨l, z⟩, rfl⟩ := bijective_endInclusion.2 y
    exact ⟨l, z, hy⟩
  have hend {l l' : Fin 3} {t : ℝ} {v v' : Circle} {r r' : R} (ht : 0 < t)
      (h : productEnd l (t, v, r) = productEnd l' (t, v', r')) : l = l' ∧ v = v' ∧ r = r' := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := (pantsEnd_eq_iff (p := (t, v)) (q := (t, v')) ht ht).1 h1
    exact ⟨h3, congrArg Prod.snd h4, h2⟩
  refine ⟨ψ, ⟨hΛ, hψ, fun s O hO hO1 => ?_, fun {l t v r x} hl ht htΛ hx => ?_,
    fun {x y} hx hy hxy => ?_, Z, ζ, hZ, hζ, fun s x hx => ?_, fun p hp => ?_⟩, hψΞ⟩
  · have h1 := (hκ s).carriesField O hO fun x hx => (hO1 x hx).trans_le hr
    have h2 : (fun x : O => κ s x.1) = fun x : O => ψ s x.1 :=
      funext fun x => (hψκ s x.1 (hO1 x.1 x.2)).symm
    exact h2 ▸ h1
  · have h1 := htime ht hx
    obtain ⟨l', y, h2⟩ := hex x (h1.symm ▸ ht)
    rw [h1] at h2
    obtain ⟨rfl, rfl, rfl⟩ := hend ht (((hneck ht y).symm.trans (congrArg pantsProj h2)).trans hx)
    obtain ⟨y', hy', h3⟩ := hrefl l' hl y
    refine ⟨(pantsHalf α hn).neck (Λ - t, endInclusion α l' y'), ?_, ?_⟩
    · rw [hψΞ _ _ _ _ ⟨by linarith, by linarith⟩, h3 t ⟨ht, htΛ⟩, ← h2, hψΞ _ _ _ _ ⟨ht, htΛ⟩]
    · rw [hneck (by linarith), hy']
  · rcases le_or_gt ((pantsHalf α hn).neckTime x) 0 with hx0 | hx0 <;>
      rcases le_or_gt ((pantsHalf α hn).neckTime y) 0 with hy0 | hy0
    · rw [hψκ _ x (by linarith), hψκ _ y (by linarith)] at hxy
      exact (hκκ x y hx0 hy0 hxy.symm).elim
    · obtain ⟨l, z, h1⟩ := hex y hy0
      rw [hψκ _ x (by linarith), ← h1, hψΞ _ _ _ _ ⟨hy0, hy⟩] at hxy
      exact (hκΞ _ _ _ _ _ _ hx0 ⟨hy0, hy⟩ hxy.symm).elim
    · obtain ⟨l, z, h1⟩ := hex x hx0
      rw [hψκ _ y (by linarith), ← h1, hψΞ _ _ _ _ ⟨hx0, hx⟩] at hxy
      exact (hκΞ _ _ _ _ _ _ hy0 ⟨hx0, hx⟩ hxy).elim
    · obtain ⟨l, z, h1⟩ := hex x hx0
      obtain ⟨l', z', h2⟩ := hex y hy0
      rw [← h1, ← h2, hψΞ _ _ _ _ ⟨hx0, hx⟩, hψΞ _ _ _ _ ⟨hy0, hy⟩] at hxy
      obtain ⟨rfl, h3⟩ := hne _ _ _ _ _ _ _ _ ⟨hy0, hy⟩ ⟨hx0, hx⟩ hxy
      have hl : l' ≠ 0 := fun h4 => absurd (h3 h4) (by decide)
      obtain ⟨z'', h4, h5⟩ := hrefl l' hl z
      rw [← h5 _ ⟨hx0, hx⟩] at hxy
      have h7 : Λ - (pantsHalf α hn).neckTime x ∈ Ioo 0 Λ := ⟨sub_pos.2 hx, sub_lt_self _ hx0⟩
      obtain ⟨h6, rfl⟩ := Prod.ext_iff.1 ((hΞ (-1) l').injOn (x₁ := (_, z')) (x₂ := (_, z''))
        ⟨hy0, hy⟩ h7 hxy)
      refine ⟨l', _, _, _, hl, hx0, hx, (congrArg pantsProj h1.symm).trans (hneck hx0 z), ?_⟩
      refine (congrArg pantsProj h2.symm).trans ((hneck hy0 z').trans ?_)
      rw [h4]
      exact congrArg (fun t => productEnd l' (t, _)) h6
  · rcases le_or_gt ((pantsHalf α hn).neckTime x) 0 with hx0 | hx0
    · rw [hψκ _ x (by linarith)]
      refine iff_of_false (hζκ s x hx0) ?_
      rintro ⟨t, v, r, ht, h1⟩
      exact hx0.not_gt ((htime ht h1).symm ▸ ht)
    · obtain ⟨l, z, h1⟩ := hex x hx0
      rw [← h1, hψΞ _ _ _ _ ⟨hx0, hx⟩, hζΞ _ _ _ _ ⟨hx0, hx⟩]
      constructor
      · rintro rfl
        exact ⟨_, _, _, hx0, hneck hx0 z⟩
      · rintro ⟨t, v, r, ht, h2⟩
        obtain rfl : (pantsHalf α hn).neckTime x = t := by
          rw [← htime ht h2, h1]
        exact (hend hx0 ((hneck hx0 z).symm.trans h2)).1
  · rcases hrest p hp with ⟨s, x, hx, h1⟩ | ⟨s, l, t, y, ht, h1⟩
    · exact ⟨s, x, lt_trans hx hΛ, (hψκ s x hx).trans h1⟩
    · exact ⟨s, _, ((pantsHalf α hn).isProductEnd.height (t, _) ht.1).trans_lt ht.2,
        (hψΞ s l t y ht).trans h1⟩

end FurtherProofs.PropertyP
