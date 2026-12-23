import Canon.Lemmas.Links2.Proofs.RibbonSlices.PictureLayers

/-!
# Slices of pictures of ribbon graphs

A slice is an elementary ribbon graph between vertical strands.  The slices of the proofs, which are
cut out of the picture of a ribbon graph, are the official ones.

## Main statements

* `Published2.Links.RibbonLayers.isSlice_pictureFigure_iff`: slices agree.
-/

noncomputable section

open CategoryTheory Set Topology
open Canon (TangleEnd)
open Canon.Skein (IsFramedLeft SpacePicture coord flatCoupon)
open Published2.Links.RibbonLevel (Coupon piece slice)
open Published2.RibbonSlices (IsPiece IsRegularCurve IsTransverseLevel IsRowAt IsSlice IsTransverse
  IsVertical part)
open RibbonSkein.OtherBridge (squarePoint)

universe v u

namespace Published2.Links.RibbonLayers

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {P : SpacePicture V (Coupon V)}

/-- The figure of a part of a picture is the part of its figure. -/
theorem pictureFigure_restrict (R : Set (ℝ × ℝ × ℝ)) :
    pictureFigure (P.restrict (place ⁻¹' R)) = part (pictureFigure P) R := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨d, ⟨hd, hR⟩, n, hn, rfl⟩
      exact ⟨⟨d, hd, n, hn, rfl⟩, hR⟩
    · rintro ⟨⟨d, hd, n, hn, rfl⟩, hR⟩
      exact ⟨d, ⟨hd, hR⟩, n, hn, rfl⟩
  · ext κ
    constructor
    · rintro ⟨k, ⟨hk, q, hq⟩, rfl⟩
      exact ⟨⟨k, hk, rfl⟩, couponPoint q, hq⟩
    · rintro ⟨⟨k, hk, rfl⟩, q, hq⟩
      exact ⟨k, ⟨hk, squarePoint q, hq⟩, rfl⟩

private instance : PreconnectedSpace (Icc (0 : ℝ × ℝ) 1) :=
  Subtype.preconnectedSpace (Icc_prod_eq (0 : ℝ × ℝ) 1 ▸ isPreconnected_Icc.prod isPreconnected_Icc)

/-- The coupons of a part of a picture are flat if the part is a neighbourhood of them. -/
theorem HasFlatCoupons.restrict (hP : HasFlatCoupons P) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ k ∈ P.coupons, (∃ q, k.1 q ∈ U) → ∀ q, U ∈ 𝓝 (k.1 q)) :
    HasFlatCoupons (P.restrict U) where
  injOn := hP.injOn.mono fun _ h => h.1
  flat k hk := hP.flat k hk.1
  exists_port k hk q hq := hP.exists_port k hk.1 q (by
    obtain ⟨d, hd, he⟩ := hq
    exact ⟨d, hd.1, he⟩)
  along k hk q p hq d hd := hP.along k hk.1 q p hq d hd.1
  leg k hk q p hq N hN := (hP.leg k hk.1 q p hq _ (Filter.inter_mem hN (hU k hk.1 hk.2 q))).mono
    fun _ ⟨_, ⟨d, hd, rfl⟩, hz, hy⟩ => ⟨_, ⟨d, ⟨hd, hz.2⟩, rfl⟩, hz.1, hy⟩

/-- A closed part of a picture of regular curves consists of regular curves. -/
theorem isRegularCurve_restrict (hT : IsRegularCurve (pictureFigure P))
    {U K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsClosed K)
    (h : ∀ z ∈ P.ribbonSet, z ∈ U ↔ z ∈ K) : IsRegularCurve (pictureFigure (P.restrict U)) := by
  refine hT.of_subset ?_ ?_
  · rintro _ ⟨d, hd, n, hn, rfl⟩
    exact ⟨d, hd.1, n, hn, rfl⟩
  · have : Prod.fst '' (pictureFigure (P.restrict U)).1 =
        Prod.fst '' (pictureFigure P).1 ∩ place.symm ⁻¹' K := by
      ext p
      constructor
      · rintro ⟨_, ⟨d, hd, n, hn, rfl⟩, rfl⟩
        exact ⟨⟨_, ⟨d, hd.1, n, hn, rfl⟩, rfl⟩, by simpa using (h _ ⟨d, hd.1, rfl⟩).1 hd.2⟩
      · rintro ⟨⟨_, ⟨d, hd, n, hn, rfl⟩, rfl⟩, hK⟩
        exact ⟨_, ⟨d, ⟨hd, (h _ ⟨d, hd, rfl⟩).2 (by simpa using hK)⟩, n, hn, rfl⟩, rfl⟩
    rw [this]
    exact hT.isCompact.inter_right (hK.preimage place.symm.continuous)

section Slab

variable (hP : HasFlatCoupons P) {a b : ℝ} (ha : IsTransverseLevel (pictureFigure P) a)
  (hb : IsTransverseLevel (pictureFigure P) b)

include hP ha hb in
/-- A coupon that meets the slab between two transverse planes lies inside it. -/
theorem mem_Ioo_of_mem
    {k : (Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) × Canon.CouponLabel V (Coupon V)}
    (hk : k ∈ P.coupons) {q₀ : Icc (0 : ℝ × ℝ) 1} (h₀ : k.1 q₀ 1 ∈ Icc a b)
    (q : Icc (0 : ℝ × ℝ) 1) : k.1 q 1 ∈ Ioo a b := by
  have hcont : Continuous fun q => k.1 q 1 := by
    obtain ⟨c, r, h, -, -, hk1⟩ := hP.flat k hk
    simp only [hk1, flatCoupon]
    fun_prop
  have hne : ∀ t, IsTransverseLevel (pictureFigure P) t → ∀ q, k.1 q 1 ≠ t := fun t ht q =>
    ht.2 _ ⟨k, hk, rfl⟩ (couponPoint q)
  constructor
  · by_contra! h
    obtain ⟨q', -, h'⟩ := isPreconnected_univ.intermediate_value (mem_univ q) (mem_univ q₀)
      hcont.continuousOn ⟨h, h₀.1⟩
    exact hne a ha q' h'
  · by_contra! h
    obtain ⟨q', -, h'⟩ := isPreconnected_univ.intermediate_value (mem_univ q₀) (mem_univ q)
      hcont.continuousOn ⟨h₀.2, h⟩
    exact hne b hb q' h'

/-- A transverse plane is transverse for each part of a picture. -/
theorem isTransverseLevel_restrict {t : ℝ} (ht : IsTransverseLevel (pictureFigure P) t)
    (U : Set (EuclideanSpace ℝ (Fin 3))) : IsTransverseLevel (pictureFigure (P.restrict U)) t := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨d, hd, n, hn, rfl⟩
    exact ht.1 _ ⟨d, hd.1, n, hn, rfl⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact ht.2 _ ⟨k, hk.1, rfl⟩

variable (hT : IsRegularCurve (pictureFigure P)) (hl : ∀ d ∈ P.ribbons, IsFramedLeft d)
  {U K : Set (EuclideanSpace ℝ (Fin 3))} (hU : ∀ z ∈ U, z 1 ∈ Icc a b) (hK : IsClosed K)
  (hUK : ∀ z ∈ P.ribbonSet, z ∈ U ↔ z ∈ K)

include hP ha hb hU in
/-- The part of a picture in a region of the slab lies in the slab. -/
theorem mem_Icc_restrict : ∀ z ∈ (P.restrict U).points, z 1 ∈ Icc a b := by
  rintro _ (⟨d, hd, rfl⟩ | hz)
  · exact hU _ hd.2
  · obtain ⟨k, ⟨hk, q₀, hq₀⟩, q, rfl⟩ := mem_iUnion₂.1 hz
    exact Ioo_subset_Icc_self (mem_Ioo_of_mem hP ha hb hk (hU _ hq₀) q)

include hP ha hb hU hT hl hK hUK in
/-- Vertical layers agree in regions of the slab. -/
theorem isVertical_restrict_iff (hab : a < b) {l : List (TangleEnd V)} :
    IsVertical (pictureFigure (P.restrict U)) a b l ↔
      Canon.Skein.IsVertical (P.restrict U) l a b := by
  rw [isVertical_pictureFigure_iff (isRegularCurve_restrict hT hK hUK) (fun d hd => hl d hd.1)
    (mem_Icc_restrict hP ha hb hU) hab]
  exact and_iff_left ⟨isTransverseLevel_restrict ha U, isTransverseLevel_restrict hb U⟩

include hP ha hb hU hT hl hK hUK in
/-- Elementary pieces agree in regions of the slab. -/
theorem isPiece_restrict_iff (hU' : ∀ k ∈ P.coupons, (∃ q, k.1 q ∈ U) → ∀ q, U ∈ 𝓝 (k.1 q))
    {g : Canon.SlicedTangle.Generator V (Coupon V)} :
    IsPiece (pictureFigure (P.restrict U)) a b (piece g) ↔
      Canon.Skein.IsElementary (P.restrict U) a b g ∧
        IsTransverse (pictureFigure (P.restrict U)) := by
  rw [IsFlatPicture.isPiece_iff ⟨isRegularCurve_restrict hT hK hUK, fun d hd => hl d hd.1,
    mem_Icc_restrict hP ha hb hU, hP.restrict hU'⟩]
  simp [isTransverseLevel_restrict ha U, isTransverseLevel_restrict hb U]

end Slab

/-- A wall misses a picture in both versions. -/
theorem walls_iff (hl : ∀ d ∈ P.ribbons, IsFramedLeft d) {a b : ℝ} {f g : ℝ → ℝ} :
    (∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc a b → p.2.1 = f p.2.2 ∨ p.2.1 = g p.2.2 →
      (∀ z ∈ (pictureFigure P).1, z.1 ≠ p) ∧ ∀ κ ∈ (pictureFigure P).2, ∀ q, κ.1 q ≠ p) ↔
    ∀ z ∈ P.points, z 1 ∈ Icc a b → z 0 ≠ f (z 1) ∧ z 0 ≠ g (z 1) := by
  constructor
  · intro h z hz hzh
    have h' : ¬(z 0 = f (z 1) ∨ z 0 = g (z 1)) := fun hfg => by
      obtain ⟨h1, h2⟩ := h (place z) hzh hfg
      rcases hz with ⟨d, hd, rfl⟩ | hz
      · exact h1 _ (mem_pictureFigure hd (hl d hd)) rfl
      · obtain ⟨k, hk, q, rfl⟩ := mem_iUnion₂.1 hz
        exact h2 _ ⟨k, hk, rfl⟩ (couponPoint q) rfl
    exact not_or.1 h'
  · intro h p hp hfg
    refine ⟨?_, ?_⟩
    · rintro _ ⟨d, hd, n, hn, rfl⟩ rfl
      obtain ⟨h1, h2⟩ := h _ (Or.inl ⟨d, hd, rfl⟩) hp
      exact hfg.elim h1 h2
    · rintro _ ⟨k, hk, rfl⟩ q rfl
      obtain ⟨h1, h2⟩ := h _ (Or.inr (mem_iUnion₂.2 ⟨k, hk, mem_range_self (squarePoint q)⟩)) hp
      exact hfg.elim h1 h2

/-- The points of the slab on one side of a wall, with the wall, are a closed set. -/
theorem isClosed_le_wall {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    IsClosed {z : EuclideanSpace ℝ (Fin 3) | z 1 ∈ Icc a b ∧ z 0 ≤ f (z 1)} ∧
      IsClosed {z : EuclideanSpace ℝ (Fin 3) | z 1 ∈ Icc a b ∧ f (z 1) ≤ z 0} := by
  have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 3) => z 1 := by fun_prop
  have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 3) => z 0 := by fun_prop
  have hs := (isClosed_Icc (a := a) (b := b)).preimage h1
  have hf' : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) => f (z 1))
      ((fun z : EuclideanSpace ℝ (Fin 3) => z 1) ⁻¹' Icc a b) :=
    hf.comp h1.continuousOn fun _ h => h
  exact ⟨hs.isClosed_le h0.continuousOn hf', hs.isClosed_le hf' h0.continuousOn⟩

/-- A region between two walls that miss a coupon of it is a neighbourhood of the coupon. -/
theorem mem_nhds_of_walls (hP : HasFlatCoupons P) {a b : ℝ} {f g : ℝ → ℝ}
    (ha : IsTransverseLevel (pictureFigure P) a) (hb : IsTransverseLevel (pictureFigure P) b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hw : ∀ z ∈ P.points, z 1 ∈ Icc a b → z 0 ≠ f (z 1) ∧ z 0 ≠ g (z 1))
    {k : (Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) × Canon.CouponLabel V (Coupon V)}
    (hk : k ∈ P.coupons) {q₀ : Icc (0 : ℝ × ℝ) 1}
    (h₀ : k.1 q₀ ∈ {z : EuclideanSpace ℝ (Fin 3) | z 1 ∈ Icc a b ∧ f (z 1) < z 0 ∧ z 0 < g (z 1)})
    (q : Icc (0 : ℝ × ℝ) 1) :
    {z : EuclideanSpace ℝ (Fin 3) | z 1 ∈ Icc a b ∧ f (z 1) < z 0 ∧ z 0 < g (z 1)} ∈ 𝓝 (k.1 q) := by
  have hcont : Continuous k.1 := by
    obtain ⟨c, r, h, -, -, hk1⟩ := hP.flat k hk
    rw [funext hk1]
    simp only [flatCoupon]
    fun_prop
  have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 3) => z 1 := by fun_prop
  have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 3) => z 0 := by fun_prop
  have hmem := mem_Ioo_of_mem hP ha hb hk h₀.1
  have hne (q) := hw (k.1 q) (Or.inr (mem_iUnion₂.2 ⟨k, hk, mem_range_self q⟩))
    (Ioo_subset_Icc_self (hmem q))
  have hwall {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) : Continuous fun q => u (k.1 q 1) :=
    hu.comp_continuous (h1.comp hcont) fun q => Ioo_subset_Icc_self (hmem q)
  have hlt : f (k.1 q 1) < k.1 q 0 := by
    by_contra! h
    obtain ⟨q', -, h'⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ q) (mem_univ q₀)
      (h0.comp hcont).continuousOn (hwall hf).continuousOn h h₀.2.1.le
    exact (hne q').1 h'
  have hgt : k.1 q 0 < g (k.1 q 1) := by
    by_contra! h
    obtain ⟨q', -, h'⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ q₀) (mem_univ q)
      (h0.comp hcont).continuousOn (hwall hg).continuousOn h₀.2.2.le h
    exact (hne q').2 h'
  have hat {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) :
      ContinuousAt (fun z : EuclideanSpace ℝ (Fin 3) => u (z 1)) (k.1 q) :=
    ContinuousAt.comp (f := fun z : EuclideanSpace ℝ (Fin 3) => z 1)
      (hu.continuousAt (Icc_mem_nhds (hmem q).1 (hmem q).2)) h1.continuousAt
  filter_upwards [h1.continuousAt.eventually (Icc_mem_nhds (hmem q).1 (hmem q).2),
    (hat hf).eventually_lt h0.continuousAt hlt, h0.continuousAt.eventually_lt (hat hg) hgt]
    with z h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Slices agree**: for every picture whose ribbons are regular curves with the framing on the
left and whose coupons are flat, the official slices between two heights are the slices of the
proofs whose planes at both ends are transverse and whose ribbons cross transversely. -/
theorem isSlice_pictureFigure_iff (hT : IsRegularCurve (pictureFigure P))
    (hl : ∀ d ∈ P.ribbons, IsFramedLeft d) (hP : HasFlatCoupons P) {a b : ℝ}
    {x : Canon.SlicedTangle.Slice V (Coupon V)} :
    IsSlice (pictureFigure P) a b (slice x) ↔ Canon.Skein.IsSlice P x a b ∧
      IsTransverseLevel (pictureFigure P) a ∧ IsTransverseLevel (pictureFigure P) b ∧
      IsTransverse (part (pictureFigure P) {p | p.2.2 ∈ Icc a b}) := by
  -- the two versions of the three parts, for given walls
  have key : ∀ f g : ℝ → ℝ, ContinuousOn f (Icc a b) → ContinuousOn g (Icc a b) → a < b →
      (∀ z ∈ P.points, z 1 ∈ Icc a b → z 0 ≠ f (z 1) ∧ z 0 ≠ g (z 1)) →
      IsTransverseLevel (pictureFigure P) a → IsTransverseLevel (pictureFigure P) b →
      ((IsVertical (part (pictureFigure P) {p | p.2.2 ∈ Icc a b ∧ p.2.1 < f p.2.2}) a b x.left ∧
        IsPiece (part (pictureFigure P) {p | p.2.2 ∈ Icc a b ∧ f p.2.2 < p.2.1 ∧ p.2.1 < g p.2.2})
          a b (piece x.gen) ∧
        IsVertical (part (pictureFigure P) {p | p.2.2 ∈ Icc a b ∧ g p.2.2 < p.2.1}) a b x.right) ↔
      (Canon.Skein.IsVertical (P.restrict {z | z 1 ∈ Icc a b ∧ z 0 < f (z 1)}) x.left a b ∧
        Canon.Skein.IsElementary (P.restrict {z | z 1 ∈ Icc a b ∧ f (z 1) < z 0 ∧ z 0 < g (z 1)})
          a b x.gen ∧
        Canon.Skein.IsVertical (P.restrict {z | z 1 ∈ Icc a b ∧ g (z 1) < z 0}) x.right a b) ∧
      IsTransverse (part (pictureFigure P) {p | p.2.2 ∈ Icc a b})) := by
    intro f g hf hg hab hw ha hb
    have hw' : ∀ z ∈ P.ribbonSet, z 1 ∈ Icc a b → z 0 ≠ f (z 1) ∧ z 0 ≠ g (z 1) := fun z hz =>
      hw z (Or.inl hz)
    have h1 := isVertical_restrict_iff hP ha hb hT hl
      (U := {z | z 1 ∈ Icc a b ∧ z 0 < f (z 1)}) (fun z hz => hz.1) (isClosed_le_wall hf).1
      (fun z hz => ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, h.2.lt_of_ne (hw' z hz h.1).1⟩⟩) hab
      (l := x.left)
    have h3 := isVertical_restrict_iff hP ha hb hT hl
      (U := {z | z 1 ∈ Icc a b ∧ g (z 1) < z 0}) (fun z hz => hz.1) (isClosed_le_wall hg).2
      (fun z hz => ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, h.2.lt_of_ne' (hw' z hz h.1).2⟩⟩) hab
      (l := x.right)
    have h2 := isPiece_restrict_iff hP ha hb hT hl
      (U := {z | z 1 ∈ Icc a b ∧ f (z 1) < z 0 ∧ z 0 < g (z 1)}) (fun z hz => hz.1)
      ((isClosed_le_wall hf).2.inter (isClosed_le_wall hg).1)
      (fun z hz => ⟨fun h => ⟨⟨h.1, h.2.1.le⟩, h.1, h.2.2.le⟩, fun h => ⟨h.1.1,
        h.1.2.lt_of_ne' (hw' z hz h.1.1).1, h.2.2.lt_of_ne (hw' z hz h.1.1).2⟩⟩)
      (fun k hk ⟨q₀, hq₀⟩ q => mem_nhds_of_walls hP ha hb hf hg hw hk hq₀ q) (g := x.gen)
    rw [← pictureFigure_restrict, ← pictureFigure_restrict, ← pictureFigure_restrict]
    refine (and_congr h1 (and_congr h2 h3)).trans ⟨fun ⟨hL, ⟨hM, ht⟩, hR⟩ => ⟨⟨hL, hM, hR⟩, ?_⟩,
      fun ⟨⟨hL, hM, hR⟩, ht⟩ => ⟨hL, ⟨hM, ?_⟩, hR⟩⟩
    · -- ribbons behind one another lie in one of the three parts
      rintro _ ⟨⟨d, hd, n, hn, rfl⟩, hh⟩ _ ⟨⟨d', hd', n', hn', rfl⟩, hh'⟩ he hne
      have hz : d.framed.proj 0 ≠ f (d.framed.proj 1) ∧ d.framed.proj 0 ≠ g (d.framed.proj 1) :=
        hw' _ ⟨d, hd, rfl⟩ hh
      have e0 : d.framed.proj 0 = d'.framed.proj 0 := congrArg Prod.fst he
      have e1 : d.framed.proj 1 = d'.framed.proj 1 := congrArg Prod.snd he
      rcases lt_or_gt_of_ne hz.1 with hf' | hf'
      · have hz' := hf'
        rw [e0, e1] at hz'
        exact absurd (((h1.2 hL).2.1 _ hh).eq_of_snd_eq ⟨d, ⟨hd, hh, hf'⟩, n, hn, rfl⟩
          ⟨d', ⟨hd', hh', hz'⟩, n', hn', rfl⟩ rfl e1.symm e0).1 hne
      rcases lt_or_gt_of_ne hz.2 with hg' | hg'
      · have hz' := And.intro hf' hg'
        rw [e0, e1] at hz'
        exact ht _ ⟨d, ⟨hd, hh, hf', hg'⟩, n, hn, rfl⟩ _ ⟨d', ⟨hd', hh', hz'⟩, n', hn', rfl⟩ he hne
      · have hz' := hg'
        rw [e0, e1] at hz'
        exact absurd (((h3.2 hR).2.1 _ hh).eq_of_snd_eq ⟨d, ⟨hd, hh, hg'⟩, n, hn, rfl⟩
          ⟨d', ⟨hd', hh', hz'⟩, n', hn', rfl⟩ rfl e1.symm e0).1 hne
    · rintro _ ⟨d, hd, n, hn, rfl⟩ _ ⟨d', hd', n', hn', rfl⟩ he hne
      exact ht _ ⟨⟨d, hd.1, n, hn, rfl⟩, hd.2.1⟩ _ ⟨⟨d', hd'.1, n', hn', rfl⟩, hd'.2.1⟩ he hne
  constructor
  · intro H
    have ha := H.isRowAt_bottom.isTransverseLevel
    have hb := H.isRowAt_top.isTransverseLevel
    have hab := H.lt
    obtain ⟨f, g, hf, hg, hfg, hw, h⟩ := H
    rw [walls_iff hl] at hw
    obtain ⟨h', ht⟩ := (key f g hf hg hab hw ha hb).1 h
    exact ⟨⟨f, g, hf, hg, hfg, hw, h'⟩, ha, hb, ht⟩
  · rintro ⟨⟨f, g, hf, hg, hfg, hw, h⟩, ha, hb, ht⟩
    have hab : a < b := by
      cases hx : x.gen <;> rw [hx] at h
      · obtain ⟨-, ⟨-, γ, m, hm, -⟩, -⟩ := h
        exact hm.1.trans hm.2
      · obtain ⟨-, ⟨-, γ, m, hm, -⟩, -⟩ := h
        exact hm.1.trans hm.2
      · obtain ⟨-, ⟨-, γ, m, hm, -⟩, -⟩ := h
        exact hm.1.trans hm.2
      · obtain ⟨-, ⟨c, r, h, γ, -, hh, hac, hdb, -⟩, -⟩ := h
        linarith
    exact ⟨f, g, hf, hg, hfg, (walls_iff hl).2 hw, (key f g hf hg hab hw ha hb).2 ⟨h, ht⟩⟩

end Published2.Links.RibbonLayers
