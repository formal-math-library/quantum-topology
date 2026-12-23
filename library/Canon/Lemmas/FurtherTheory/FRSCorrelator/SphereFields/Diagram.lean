/-
The ribbon diagram of a network on the sphere with two bulk insertions.
-/
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SpherePair.PlaneDrawing
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereFields.Fold

/-!
# The diagram of a network on the sphere with two bulk insertions

The drawing over the plane of a network of the construction is bent into the cube: its slice stands
upright and its four columns end on the top face.

## Main definitions

* `FurtherTheory.FRSCorrelator.PlaneDrawing.diagram`: the ribbon diagram.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter RibbonGraphB
open DefectTQFT DefectTQFT.FRS DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DefectTQFT.FRS.SphereSketch hiding level
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

open SphereFields

/-- Over the plane positive pairs are those of positive area. -/
theorem area_pos_of_isPositivePair {q u v : ℝ × ℝ}
    (h : IsPositivePair sheetOrientation (worldPt q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt q u) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt q v)) :
    0 < u.1 * v.2 - u.2 * v.1 := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair sheetOrientation (worldPt q)
  let L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt q
  have h0 : 0 < σ * area (L (1, 0)) (L (0, 1)) := (hσ _ _).1 (isPositivePair_worldPt q)
  have h1 : 0 < σ * area (L u) (L v) := (hσ _ _).1 h
  have e : ∀ w : ℝ × ℝ, L w = w.1 • L (1, 0) + w.2 • L (0, 1) := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h2 : area (L u) (L v) = (u.1 * v.2 - u.2 * v.1) * area (L (1, 0)) (L (0, 1)) := by
    rw [e u, e v]
    simp [area]
    ring
  rw [h2, mul_left_comm] at h1
  exact pos_of_mul_pos_left h1 h0.le

/-- The velocity of a folded curve. -/
theorem deriv_fold_comp {f : ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    deriv (fold ∘ f) s = fderiv ℝ fold (f s) (deriv f s) :=
  deriv_comp_space (contDiff_fold.differentiable (by simp) _) (hf.differentiable (by simp) s)

/-- The derivative of a folded square of the slice. -/
theorem fderiv_fold_comp {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g) (q v : ℝ × ℝ) :
    fderiv ℝ (fun q => fold (0, g q)) q v = fderiv ℝ fold (0, g q) (0, fderiv ℝ g q v) := by
  have h := (contDiff_fold.differentiable (by simp) (0, g q)).hasFDerivAt.comp q
    ((hasFDerivAt_const (0 : ℝ) q).prodMk (hg.differentiable (by simp) q).hasFDerivAt)
  exact DFunLike.congr_fun h.fderiv v

/-- A ribbon drawn over the plane which is attached to a coupon is a leg of it in the cube. -/
theorem isLegAt_fold {f ν : ℝ → ℝ × ℝ × ℝ} {g : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {e top : Bool} {x : ℝ} (hx : (x, level top) ∈ unitSquare)
    (hw : g (x, level top) ∈ window)
    (hpos : IsPositivePair sheetOrientation (worldPt (g (x, level top)))
      (squareDeriv (worldPt ∘ g) (x, level top) (1, 0))
      (squareDeriv (worldPt ∘ g) (x, level top) (0, 1)))
    (h : IsAttachedAt (lay ∘ f) (fun s => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) lay
      (f s) (ν s)) (worldPt ∘ g) e top x) :
    IsLegAt (fold ∘ f) (fun s => fderiv ℝ fold (f s) (ν s)) (fun q => fold (0, g q)) e top x := by
  obtain ⟨h1, ⟨a, β, hβ, h2⟩, h3⟩ := h
  have he : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have h1' : f (level e) = (0, g (x, level top)) := lay_injective h1
  have hlay : ∀ p, p = ((0 : ℝ), g (x, level top)) → ∀ v : ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) lay p (0, v) :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (g (x, level top)) v, 0) := by
    rintro _ rfl v
    exact mfderiv_lay _ _
  have hv : -outward e • deriv f (level e) = (0, a • fderiv ℝ g (x, level top) (1, 0) +
      (β * outward top) • fderiv ℝ g (x, level top) (0, 1)) := by
    refine injective_mfderiv_lay (f (level e)) ((map_smul _ _ _).trans ?_)
    refine ((congrArg _ (curveVelocity_lay hf he)).symm.trans h2).trans (Eq.trans ?_
      (hlay _ h1' _).symm)
    rw [squareDeriv_worldPt_comp hg hx, squareDeriv_worldPt_comp hg hx]
    exact Prod.ext ((map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).symm rfl
  have hn : ν (level e) = (1, 0) := by
    refine injective_mfderiv_lay (f (level e)) (h3.trans ((mfderiv_lay _ _).trans ?_).symm)
    exact Prod.ext (map_zero _) rfl
  rw [squareDeriv_worldPt_comp hg hx, squareDeriv_worldPt_comp hg hx] at hpos
  have harea := area_pos_of_isPositivePair hpos
  refine ⟨congrArg fold h1', ⟨a, β, hβ, ?_⟩, ?_⟩
  · rw [deriv_fold_comp hf, ← map_smul, hv, fderiv_fold_comp hg, fderiv_fold_comp hg, h1']
    generalize fderiv ℝ g (x, level top) (1, 0) = u
    generalize fderiv ℝ g (x, level top) (0, 1) = v
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  · rw [fderiv_fold_comp hg, fderiv_fold_comp hg]
    show 0 < det3 _ _ (fderiv ℝ fold (f (level e)) (ν (level e)))
    rw [hn, h1', det3_map]
    refine mul_pos (det3_fderiv_fold_pos (hw.2.2.trans (by norm_num))) ?_
    simpa [det3] using harea

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {l r : Bool → C}
  {φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A} {hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)}
  {N : Network (spherePair φ hφ)}

/-- A ribbon in the list of legs of a coupon is attached to it. -/
theorem exists_isAttachedAt {X : WorldSheet k A} (N : Network X) {c : Fin N.graph.coupons}
    {top e : Bool} {n : Fin N.graph.ribbons} (h : (n, e) ∈ N.graph.legs c top) :
    ∃ x ∈ Ioo (0 : ℝ) 1, IsAttachedAt (N.strand n) (N.framing n) (N.plaque c) e top x := by
  obtain ⟨xs, -, hx, h2⟩ := N.legs_attached c top
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  have hi' : i < xs.length := h2.length_eq ▸ hi
  refine ⟨xs[i], hx _ (List.getElem_mem hi'), ?_⟩
  have := h2.get hi hi'
  simpa [e] using this

/-- The coupon of a bulk field has three legs at the bottom, coloured `U`, `A`, `V`. -/
theorem legs_bulkField (hN : N.IsFRS (sphereDouble φ hφ)) {b : Bool} {c : Fin N.graph.coupons}
    (hc : N.kind c = .bulkField b) :
    ∃ n₀ n₁ n₂, N.graph.legs c false = [(n₀, true), (n₁, true), (n₂, true)] ∧
      N.colouring.ribbon n₀ = l b ∧ N.colouring.ribbon n₂ = r b := by
  obtain ⟨bot, top, h1, h2, -⟩ := hN.1.1 c
  rw [hc] at h2
  rcases bot with _ | ⟨n₀, _ | ⟨n₁, _ | ⟨n₂, _ | ⟨_, _⟩⟩⟩⟩ <;>
    simp only [CouponKind.bottom, List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq,
      and_false, and_true] at h2
  exact ⟨n₀, n₁, n₂, h1.1, h2.1, h2.2.2⟩

/-- The colour of the ribbon of a side of a bulk insertion. -/
theorem colour_of_isVertical (hN : N.IsFRS (sphereDouble φ hφ)) {b above : Bool}
    {n : Fin N.graph.ribbons} (h : N.IsVertical b above n) :
    N.colouring.ribbon n = if above then l b else r b := by
  obtain ⟨c, hc, hn⟩ := h
  obtain ⟨n₀, n₁, n₂, h1, h2, h3⟩ := legs_bulkField hN hc
  rw [h1] at hn
  cases above
  · obtain rfl : n₂ = n := by simpa using hn
    exact h3
  · obtain rfl : n₀ = n := by simpa using hn
    exact h2

/-- Every side of a bulk insertion has its ribbon. -/
theorem exists_isVertical (hN : N.IsFRS (sphereDouble φ hφ)) (b above : Bool) :
    ∃ n, N.IsVertical b above n := by
  obtain ⟨c, hc, -⟩ := hN.1.2.1 b
  obtain ⟨n₀, n₁, n₂, h1, -⟩ := legs_bulkField hN hc
  cases above
  · exact ⟨n₂, c, hc, by rw [h1]; rfl⟩
  · exact ⟨n₀, c, hc, by rw [h1]; rfl⟩

/-- The free ends are the starts of the columns. -/
theorem isFree_iff (hN : N.IsFRS (sphereDouble φ hφ)) (n : Fin N.graph.ribbons) (e : Bool) :
    N.graph.IsFree (n, e) ↔ e = false ∧ ∃ b above, N.IsVertical b above n :=
  (hN.1.2.2.2.2.2 n e).trans (and_congr_right fun _ => or_iff_left fun ⟨b, _⟩ => b.elim)

omit [RightRigidCategory C] [FrobeniusObj A] in
variable (l r) in
/-- The four ends of the columns on the top face. -/
def columnEnds : Boundary C where
  pts := range fun x : Bool × Bool => (facePt x.2 (0, poleLevel x.1), faceDir x.2 (markDir x.2),
    if x.2 then l x.1 else r x.1, false)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨⟨b, above⟩, rfl⟩
    cases b <;> cases above <;>
      norm_num [facePt, poleLevel, outward, openSquare]
  framing_ne_zero := by
    rintro _ ⟨⟨b, above⟩, rfl⟩ h
    have h1 := congrArg Prod.snd h
    cases above <;> norm_num [faceDir, markDir, side] at h1
  position_injective := by
    rintro _ ⟨⟨b, above⟩, rfl⟩ _ ⟨⟨b', above'⟩, rfl⟩ h
    have h1 := congrArg Prod.fst h
    cases b <;> cases above <;> cases b' <;> cases above' <;>
      first
      | rfl
      | norm_num [facePt, poleLevel, outward] at h1

namespace PlaneDrawing

variable (P : PlaneDrawing N)

/-- The velocity of a ribbon over the plane. -/
theorem curveVelocity_eq (n : Fin N.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity (N.strand n) s = (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) lay
      (P.core n s) (deriv (P.core n) s) : EuclideanSpace ℝ (Fin 2) × ℝ) :=
  (congrArg (fun f : ℝ → Sheet × ℝ => curveVelocity f s) (P.strand_eq n)).trans
    (curveVelocity_lay (P.contDiff_core n) hs)

theorem height_eq (n : Fin N.graph.ribbons) (s : ℝ) : (N.strand n s).2 = (P.core n s).1 :=
  congrArg (fun f : ℝ → Sheet × ℝ => (f s).2) (P.strand_eq n)

/-- A column starts on its face of the slab and runs inside. -/
theorem height_of_isVertical (hN : N.IsFRS (sphereDouble φ hφ)) {b above : Bool}
    {n : Fin N.graph.ribbons} (h : N.IsVertical b above n) :
    (P.core n 0).1 = outward above ∧ ∀ s ∈ Ioc (0 : ℝ) 1, |(P.core n s).1| < 1 := by
  obtain ⟨Φ, O, -, hΦ⟩ := hN.2.1.2.2.2
  obtain ⟨g, -, -, -, -, h0, h1, -⟩ := (hΦ b).2.2.2.2.2.2.2.2.2 above n h
  refine ⟨(P.height_eq n 0).symm.trans (h0.trans ?_), fun s hs => ?_⟩
  · show (if above then (1 : ℝ) else -1) * Real.sqrt 1 = outward above
    simp [outward]
  rw [← P.height_eq]
  rcases hs.2.lt_or_eq with hs1 | rfl
  · exact (sq_lt_one_iff_abs_lt_one _).1 (h1 s ⟨hs.1, hs1⟩).2
  · obtain ⟨c, -, hn⟩ := h
    obtain ⟨x, -, hx, -⟩ := exists_isAttachedAt N (List.mem_of_getElem? hn)
    have : (N.strand n 1).2 = 0 := congrArg Prod.snd hx
    rw [this]
    norm_num

/-- The drawing lies in the slab. -/
theorem abs_height_lt (hN : N.IsFRS (sphereDouble φ hφ)) {n : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : ∀ e, N.graph.IsFree (n, e) → s ≠ level e) :
    |(P.core n s).1| < 1 := by
  by_cases hn : N.IsPlanar n
  · rw [← P.height_eq, (hN.2.1.1 n hn).1 s hs]
    norm_num
  · obtain ⟨b, above, hv⟩ : ∃ b above, N.IsVertical b above n := by
      simpa only [Network.IsPlanar, not_forall, not_not] using hn
    refine (P.height_of_isVertical hN hv).2 s ⟨lt_of_le_of_ne hs.1 (Ne.symm ?_), hs.2⟩
    exact h false ((isFree_iff hN n false).2 ⟨rfl, b, above, hv⟩)

theorem abs_height_le (hN : N.IsFRS (sphereDouble φ hφ)) {n : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : |(P.core n s).1| ≤ 1 := by
  by_cases h : ∀ e, N.graph.IsFree (n, e) → s ≠ level e
  · exact (P.abs_height_lt hN hs h).le
  · simp only [not_forall, not_not] at h
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨rfl, b, above, hv⟩ := (isFree_iff hN n e).1 he
    refine (congrArg abs (P.height_of_isVertical hN hv).1).trans_le ?_
    cases above <;> simp [outward]

/-- Near its start a column is vertical in the cube, with constant framing. -/
theorem eventually_column (hN : N.IsFRS (sphereDouble φ hφ)) {b above : Bool}
    {n : Fin N.graph.ribbons} (h : N.IsVertical b above n) :
    ∀ᶠ s in 𝓝 (0 : ℝ), fold (P.core n s) = ((facePt above (0, poleLevel b)).1,
        (facePt above (0, poleLevel b)).2, 1 / 2 + (P.core n s).1 ^ 2 / 2) ∧
      fderiv ℝ fold (P.core n s) (P.normal n s) =
        ((faceDir above (markDir above)).1, (faceDir above (markDir above)).2, 0) := by
  have h0 := (P.height_of_isVertical hN h).1
  have hc : Continuous fun s => outward above * (P.core n s).1 :=
    continuous_const.mul (P.contDiff_core n).continuous.fst
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), 1 / 2 < outward above * (P.core n s).1 := by
    refine hc.continuousAt.eventually_const_lt ?_
    show 1 / 2 < outward above * (P.core n 0).1
    rw [h0]
    cases above <;> norm_num [outward]
  filter_upwards [h1, P.column b above n h] with s hs hs'
  have e : P.core n s = ((P.core n s).1, (0, poleLevel b)) := Prod.ext rfl hs'.1
  rw [e, hs'.2]
  exact ⟨fold_near_face hs.le _, fderiv_fold_near_face hs.le _ _⟩

/-- A column ends vertically on the top face. -/
theorem isVerticalEnd (hN : N.IsFRS (sphereDouble φ hφ)) {b above : Bool}
    {n : Fin N.graph.ribbons} (h : N.IsVertical b above n) :
    IsVerticalEnd (fold ∘ P.core n) (fun s => fderiv ℝ fold (P.core n s) (P.normal n s)) false true
      (facePt above (0, poleLevel b)) (faceDir above (markDir above)) := by
  have h1 := P.eventually_column hN h
  have h2 := h1.self_of_nhds
  refine ⟨h2.1.trans ?_, h2.2, ?_⟩
  · rw [(P.height_of_isVertical hN h).1]
    cases above <;> norm_num [outward, level]
  · filter_upwards [nhdsWithin_le_nhds h1] with s hs
    exact ⟨congrArg Prod.fst hs.1, congrArg (fun p => p.2.1) hs.1, hs.2.trans h2.2.symm⟩

/-- The points of coupons lie in the slab. -/
theorem square_mem_slab (c : Fin N.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ((0, P.square c q) : ℝ × ℝ × ℝ) ∈ slab :=
  mem_slab (by simp) (P.square_mem c q hq)

theorem linearIndependent_core (n : Fin N.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (P.core n) s, P.normal n s] := by
  have h := LinearIndependent.pair_iff.1 (N.framing_independent n s hs)
  rw [P.curveVelocity_eq n hs, P.framing_eq] at h
  rw [LinearIndependent.pair_iff]
  intro a b hab
  refine h a b ?_
  have h1 := congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) lay (P.core n s)) hab
  refine Eq.trans ?_ (h1.trans (map_zero _))
  exact ((map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).symm

/-- The coupons are positive over the plane. -/
theorem isPositivePair_square (c : Fin N.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    IsPositivePair sheetOrientation (worldPt (P.square c q))
      (squareDeriv (worldPt ∘ P.square c) q (1, 0))
      (squareDeriv (worldPt ∘ P.square c) q (0, 1)) :=
  (congrArg (fun g : ℝ × ℝ → Sheet => IsPositivePair sheetOrientation (g q)
    (squareDeriv g q (1, 0)) (squareDeriv g q (0, 1))) (P.plaque_eq c)).mp
    (N.plaque_positive c q hq)

/-- The squares of the coupons are positive in the plane. -/
theorem area_square_pos (c : Fin N.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ (P.square c) q (1, 0)).1 * (fderiv ℝ (P.square c) q (0, 1)).2 -
      (fderiv ℝ (P.square c) q (1, 0)).2 * (fderiv ℝ (P.square c) q (0, 1)).1 := by
  have h := P.isPositivePair_square c hq
  rw [squareDeriv_worldPt_comp (P.contDiff_square c) hq,
    squareDeriv_worldPt_comp (P.contDiff_square c) hq] at h
  exact area_pos_of_isPositivePair h

theorem injective_fderiv_square (c : Fin N.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Function.Injective (fderiv ℝ (P.square c) q) := by
  have h := P.area_square_pos c hq
  rw [injective_iff_map_eq_zero]
  intro v hv
  have e : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) := by simp
  rw [e, map_add, map_smul, map_smul] at hv
  have h1 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, Prod.snd_add, Prod.smul_snd,
    Prod.snd_zero] at h1 h2
  refine Prod.ext (mul_right_cancel₀ h.ne' ?_) (mul_right_cancel₀ h.ne' ?_)
  · rw [Prod.fst_zero, zero_mul]
    linear_combination (fderiv ℝ (P.square c) q (0, 1)).2 * h1 -
      (fderiv ℝ (P.square c) q (0, 1)).1 * h2
  · rw [Prod.snd_zero, zero_mul]
    linear_combination (fderiv ℝ (P.square c) q (1, 0)).1 * h2 -
      (fderiv ℝ (P.square c) q (1, 0)).2 * h1

/-- Distinct points of the drawing go to distinct points of the cube. -/
theorem core_eq (hN : N.IsFRS (sphereDouble φ hφ)) {n n' : Fin N.graph.ribbons} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : fold (P.core n s) = fold (P.core n' s')) : n = n' ∧ s = s' := by
  refine N.strand_injective n n' s hs s' hs' ?_
  rw [P.strand_eq, P.strand_eq]
  exact congrArg lay (fold_inj (P.abs_height_le hN hs) (P.core_mem n s hs)
    (P.abs_height_le hN hs') (P.core_mem n' s' hs') h)

theorem square_eq {c c' : Fin N.graph.coupons} {q q' : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : fold (0, P.square c q) = fold (0, P.square c' q')) :
    c = c' ∧ q = q' := by
  have h1 := fold_inj (p := (0, P.square c q)) (q := (0, P.square c' q')) (by simp)
    (P.square_mem c q hq) (by simp) (P.square_mem c' q' hq') h
  refine N.plaque_injective c c' q hq q' hq' ?_
  rw [P.plaque_eq, P.plaque_eq]
  exact congrArg worldPt (Prod.mk.inj h1).2

theorem core_eq_square (hN : N.IsFRS (sphereDouble φ hφ)) {n : Fin N.graph.ribbons}
    {c : Fin N.graph.coupons} {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare)
    (h : fold (P.core n s) = fold (0, P.square c q)) :
    ∃ e top, (n, e) ∈ N.graph.legs c top ∧ s = level e ∧ q.2 = level top := by
  have h1 := fold_inj (q := (0, P.square c q)) (P.abs_height_le hN hs) (P.core_mem n s hs)
    (by simp) (P.square_mem c q hq) h
  exact N.strand_plaque n c s hs q hq ((congrFun (P.strand_eq n) s).trans
    ((congrArg lay h1).trans (Prod.ext (congrFun (P.plaque_eq c) q).symm rfl)))

/-- The legs of the coupons are legs in the cube. -/
theorem isLegAt (c : Fin N.graph.coupons) {top e : Bool} {n : Fin N.graph.ribbons} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (h : IsAttachedAt (N.strand n) (N.framing n) (N.plaque c) e top x) :
    IsLegAt (fold ∘ P.core n) (fun s => fderiv ℝ fold (P.core n s) (P.normal n s))
      (fun q => fold (0, P.square c q)) e top x := by
  have hq : (x, level top) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [level]⟩
  refine isLegAt_fold (P.contDiff_core n) (P.contDiff_square c) hq (P.square_mem c _ hq)
    (P.isPositivePair_square c hq) ?_
  have hν : N.framing n = fun s => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) lay
      (P.core n s) (P.normal n s) := funext (P.framing_eq n)
  rw [P.strand_eq, P.plaque_eq, hν] at h
  exact h

/-- **The ribbon diagram** of a network of the construction on the sphere with two bulk
insertions. -/
def diagram (hN : N.IsFRS (sphereDouble φ hφ)) :
    Diagram (Boundary.empty : Boundary C) (columnEnds l r) where
  graph := N.graph
  colouring := N.colouring
  strand n := fold ∘ P.core n
  framing n s := fderiv ℝ fold (P.core n s) (P.normal n s)
  plaque c q := fold (0, P.square c q)
  boundary_covered top a ha := by
    cases top
    · exact ha.elim
    · obtain ⟨⟨b, above⟩, rfl⟩ := ha
      obtain ⟨n, hn⟩ := exists_isVertical hN b above
      exact ⟨(n, false), (isFree_iff hN n false).2 ⟨rfl, b, above, hn⟩, (P.isVerticalEnd hN hn).1⟩
  plaque_upward c q hq := by
    rw [fderiv_fold_comp (P.contDiff_square c), fderiv_fold_slice]
    have := P.square_upward c q hq
    positivity
  strand_contDiff n := contDiff_fold.comp (P.contDiff_core n)
  framing_contDiff n := ((contDiff_fold.fderiv_right (m := ∞) (by simp)).comp
    (P.contDiff_core n)).clm_apply (P.contDiff_normal n)
  plaque_contDiff c := contDiff_fold.comp (contDiff_const.prodMk (P.contDiff_square c))
  framing_independent n s hs := by
    rw [deriv_fold_comp (P.contDiff_core n)]
    have h := LinearIndependent.pair_iff.1 (P.linearIndependent_core n hs)
    refine LinearIndependent.pair_iff.2 fun a b hab => h a b ?_
    rw [← map_smul, ← map_smul, ← map_add] at hab
    exact injective_fderiv_fold (P.core_mem n s hs) (hab.trans (map_zero _).symm)
  plaque_immersion c q hq v w hvw := by
    rw [fderiv_fold_comp (P.contDiff_square c), fderiv_fold_comp (P.contDiff_square c)] at hvw
    exact P.injective_fderiv_square c hq
      (Prod.mk.inj (injective_fderiv_fold (p := (0, P.square c q)) (P.square_mem c q hq) hvw)).2
  annular_periodic n hn := absurd hn (by simp [N.annular_eq n])
  strand_injective _ _ _ _ hs hs' h :=
    ⟨(P.core_eq hN hs hs' h).1, Or.inl (P.core_eq hN hs hs' h).2⟩
  plaque_injective _ _ _ _ hq hq' h := P.square_eq hq hq' h
  strand_plaque _ _ _ _ hs hq h := P.core_eq_square hN hs hq h
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := N.legs_attached c top
    refine ⟨xs, h1, h2, List.forall₂_iff_get.2 ⟨h3.length_eq, fun i hi hi' => ?_⟩⟩
    exact P.isLegAt c (h2 _ (List.getElem_mem hi')) (h3.get hi hi')
  strand_mem_openCube n s hs h :=
    fold_mem_openCube (mem_slab (P.abs_height_lt hN hs h) (P.core_mem n s hs))
  plaque_mem_openCube c q hq := fold_mem_openCube (P.square_mem_slab c hq)
  free_end := by
    rintro ⟨n, e⟩ h
    obtain ⟨rfl, b, above, hn⟩ := (isFree_iff hN n e).1 h
    refine ⟨true, _, ⟨(b, above), rfl⟩, colour_of_isVertical hN hn, ?_, P.isVerticalEnd hN hn⟩
    simp [upward, N.dir_eq n]

end PlaneDrawing

end FurtherTheory.FRSCorrelator

end
