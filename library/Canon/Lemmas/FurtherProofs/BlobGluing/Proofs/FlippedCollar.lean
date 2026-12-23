import Canon.Lemmas.FurtherProofs.BlobGluing.CollarCovers
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.OuterCollar
import Canon.Lemmas.StatementNotions.PLBlobs.Summands

/-!
# Collars on the rest of the boundary

The rest of the boundary of a manifold is a part of the boundary too.  A manifold with an external
collar on a part of its boundary is homeomorphic to the manifold with an external collar on the
rest.

## Main definitions

* `PLBlob.BoundaryPart.flip p`: the rest of the boundary, as a part of the boundary.

## Main results

* `PLBlob.BoundaryPart.exists_homeo_flip`
-/

open Set PLBlob PLTopology Function

noncomputable section

namespace PLTopology

/-- The piecewise-linear reflection of the plane that preserves the sum of the coordinates and maps
the left and the upper side of the unit square to one line. -/
def unbend (q : ℝ × ℝ) : ℝ × ℝ := (q.2 + max 0 (q.1 + q.2 - 1), q.1 - max 0 (q.1 + q.2 - 1))

theorem unbend_of_le {u t : ℝ} (h : u + t ≤ 1) : unbend (u, t) = (t, u) := by
  simp [unbend, max_eq_left (sub_nonpos.2 h)]

theorem unbend_of_ge {u t : ℝ} (h : 1 ≤ u + t) : unbend (u, t) = (u + t + t - 1, 1 - t) := by
  rw [unbend, max_eq_right (sub_nonneg.2 h)]
  ext <;> ring

theorem unbend_unbend (q : ℝ × ℝ) : unbend (unbend q) = q := by
  have h : q.2 + max 0 (q.1 + q.2 - 1) + (q.1 - max 0 (q.1 + q.2 - 1)) = q.1 + q.2 := by ring
  ext <;> simp [unbend, h]

/-- The reflection of the unit square that exchanges the lower side and the union of the left and
the upper side. -/
def cornerFlip (q : ℝ × ℝ) : ℝ × ℝ := unbend (2 * (unbend q).2, (unbend q).1 / 2)

theorem involutive_cornerFlip : Involutive cornerFlip := fun q ↦ by
  rw [cornerFlip, cornerFlip, unbend_unbend, mul_div_cancel_left₀ _ two_ne_zero,
    mul_div_cancel₀ _ two_ne_zero]
  exact unbend_unbend q

theorem cornerFlip_of_le {u t : ℝ} (h : u + t ≤ 1) : cornerFlip (u, t) = unbend (2 * u, t / 2) := by
  rw [cornerFlip, unbend_of_le h]

theorem cornerFlip_of_ge {u t : ℝ} (h : 1 ≤ u + t) :
    cornerFlip (u, t) = unbend (2 * (1 - t), (u + t + t - 1) / 2) := by
  rw [cornerFlip, unbend_of_ge h]

theorem cornerFlip_one {t : ℝ} (ht : t ∈ Icc 0 1) : cornerFlip (1, t) = (1, 1 - t) := by
  rw [cornerFlip_of_ge (le_add_of_nonneg_right ht.1), unbend_of_ge (by linarith [ht.2])]
  ext <;> ring

theorem isPLOn_cornerFlip : IsPLOn cornerFlip univ := by
  have h1 : IsPLOn (Prod.fst : ℝ × ℝ → ℝ) univ := isPLOn_affine (LinearMap.fst ℝ ℝ ℝ).toAffineMap _
  have h2 : IsPLOn (Prod.snd : ℝ × ℝ → ℝ) univ := isPLOn_affine (LinearMap.snd ℝ ℝ ℝ).toAffineMap _
  have h : IsPLOn unbend univ := by
    have h3 := (isPLOn_const 0 univ).max ((h1.add h2).sub (isPLOn_const 1 univ))
    exact (h2.add h3).prodMk (h1.sub h3)
  have h' : IsLinearMap ℝ fun q : ℝ × ℝ ↦ (2 * q.2, q.1 / 2) :=
    ⟨fun x y ↦ by ext <;> simp <;> ring, fun c x ↦ by ext <;> simp <;> ring⟩
  exact h.comp ((isPLOn_of_isLinearMap h' univ).comp h (mapsTo_univ _ _)) (mapsTo_univ _ _)

/-- The points of the plane over a point of a manifold with two external collars. -/
def IsOver (a b m : Prop) (q : ℝ × ℝ) : Prop :=
  q.1 = 0 ∧ (q.2 = 0 ∧ m ∨ q.2 ∈ Icc 0 1 ∧ a) ∨
    q.1 ∈ Icc 0 1 ∧ (q.2 = 0 ∧ b ∨ q.2 = 1 ∧ a ∨ q.2 ∈ Icc 0 1 ∧ a ∧ b)

theorem IsOver.cornerFlip {a b m : Prop} {q : ℝ × ℝ} (h : IsOver a b m q) :
    IsOver b a m (cornerFlip q) := by
  obtain ⟨u, t⟩ := q
  rcases h with ⟨rfl : u = 0, ⟨rfl : t = 0, h⟩ | ⟨ht, h⟩⟩ |
    ⟨hu, ⟨rfl : t = 0, h⟩ | ⟨rfl : t = 1, h⟩ | ⟨ht, h⟩⟩
  · rw [cornerFlip_of_le (by norm_num), unbend_of_le (by norm_num)]
    exact .inl ⟨by norm_num, .inl ⟨by norm_num, h⟩⟩
  · have h1 : t ≤ 1 := ht.2
    have h0 : 0 ≤ t := ht.1
    rw [cornerFlip_of_le (by linarith), unbend_of_le (by linarith)]
    exact .inr ⟨⟨by linarith, by linarith⟩, .inl ⟨by norm_num, h⟩⟩
  · have h1 : u ≤ 1 := hu.2
    have h0 : 0 ≤ u := hu.1
    rw [cornerFlip_of_le (by linarith)]
    rcases le_total (2 * u) 1 with h2 | h2
    · rw [unbend_of_le (by linarith)]
      exact .inl ⟨by norm_num, .inr ⟨⟨by linarith, by linarith⟩, h⟩⟩
    · rw [unbend_of_ge (by linarith)]
      exact .inr ⟨⟨by linarith, by linarith⟩, .inr (.inl ⟨by norm_num, h⟩)⟩
  · have h1 : u ≤ 1 := hu.2
    have h0 : 0 ≤ u := hu.1
    rw [cornerFlip_of_ge (by linarith), unbend_of_le (by linarith)]
    exact .inr ⟨⟨by linarith, by linarith⟩, .inl ⟨by norm_num, h⟩⟩
  · obtain ⟨hu0 : 0 ≤ u, hu1 : u ≤ 1⟩ := hu
    obtain ⟨ht0 : 0 ≤ t, ht1 : t ≤ 1⟩ := ht
    have key : (PLTopology.cornerFlip (u, t)).1 ∈ Icc 0 1 ∧
        (PLTopology.cornerFlip (u, t)).2 ∈ Icc 0 1 := by
      rcases le_total (u + t) 1 with h1 | h1
      · rw [cornerFlip_of_le h1]
        rcases le_total (2 * u + t / 2) 1 with h2 | h2
        · rw [unbend_of_le h2]
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · rw [unbend_of_ge h2]
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rw [cornerFlip_of_ge h1]
        rcases le_total (2 * (1 - t) + (u + t + t - 1) / 2) 1 with h2 | h2
        · rw [unbend_of_le h2]
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · rw [unbend_of_ge h2]
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    exact .inr ⟨key.1, .inr (.inr ⟨key.2, h.2, h.1⟩)⟩

theorem isOver_cornerFlip_iff {a b m : Prop} {q : ℝ × ℝ} :
    IsOver b a m (cornerFlip q) ↔ IsOver a b m q :=
  ⟨fun h ↦ involutive_cornerFlip q ▸ h.cornerFlip, .cornerFlip⟩

/-- The homeomorphism given by a homeomorphism of the plane of the first two coordinates. -/
def planeHomeo (N : ℕ) {f g : ℝ × ℝ → ℝ × ℝ} (hf : IsPLOn f univ) (hg : IsPLOn g univ)
    (hgf : LeftInverse g f) (hfg : LeftInverse f g) :
    PLHomeo (univ : Set (Fin (N + 2) → ℝ)) (univ : Set (Fin (N + 2) → ℝ)) :=
  let F (f : ℝ × ℝ → ℝ × ℝ) (q : Fin (N + 2) → ℝ) : Fin (N + 2) → ℝ :=
    Fin.cons (f (q 0, q 1)).1 (Fin.cons (f (q 0, q 1)).2 (Fin.tail (Fin.tail q)))
  have hF {f : ℝ × ℝ → ℝ × ℝ} (hf : IsPLOn f univ) :
      IsPL fun q : (univ : Set (Fin (N + 2) → ℝ)) ↦
        (⟨F f q, trivial⟩ : (univ : Set (Fin (N + 2) → ℝ))) := by
    have hf' := hf.comp ((isPLOn_apply (0 : Fin (N + 2)) univ).prodMk (isPLOn_apply 1 univ))
      (mapsTo_univ _ _)
    have h1 := (isPLOn_affine (LinearMap.fst ℝ ℝ ℝ).toAffineMap univ).comp hf' (mapsTo_univ _ _)
    have h2 := (isPLOn_affine (LinearMap.snd ℝ ℝ ℝ).toAffineMap univ).comp hf' (mapsTo_univ _ _)
    exact (isPL_iff_isPLOn (f' := F f) fun _ ↦ rfl).2 fun _ _ ↦ ⟨univ, Filter.univ_mem,
      isPLOn_pi (Fin.cases h1 (Fin.cases h2 fun i ↦ isPLOn_apply i.succ.succ _))⟩
  have hFF {f g : ℝ × ℝ → ℝ × ℝ} (h : LeftInverse g f) (q) : F g (F f q) = q := by
    have h' : g (F f q 0, F f q 1) = (q 0, q 1) := h _
    exact funext (Fin.cases (congrArg Prod.fst h') (Fin.cases (congrArg Prod.snd h') fun i ↦ rfl))
  { toFun q := ⟨F f q, trivial⟩
    invFun q := ⟨F g q, trivial⟩
    left_inv q := Subtype.ext (hFF hgf q)
    right_inv q := Subtype.ext (hFF hfg q)
    continuous_toFun := (hF hf).continuous
    continuous_invFun := (hF hg).continuous
    isPL_toFun := hF hf
    isPL_invFun := hF hg }

end PLTopology

namespace PLBlob.BoundaryPart

variable {k : ℕ} {M : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y)

/-- A part of the boundary is the closure of the complement of the rest. -/
theorem closure_compl_range_restIncl : closure (range p.restIncl)ᶜ = range p.incl := by
  obtain ⟨ι, -, -, hι⟩ := p.exists_corner
  refine subset_antisymm (closure_minimal (fun q hq ↦ ?_)
    (isCompact_range p.isPL_incl.continuous).isClosed) ?_
  · by_contra h
    exact hq (p.range_restIncl ▸ subset_closure h)
  · rintro _ ⟨y, rfl⟩
    refine map_mem_closure p.isPL_incl.continuous (Y.dense_compl_rim y) fun y hy ↦ ?_
    rintro ⟨x, hx⟩
    obtain ⟨z, -, rfl⟩ := (hι x y).1 hx
    exact hy (Y.bdryIncl_mem_rim z)

/-- The rest of the boundary, as a part of the boundary. -/
def flip : BoundaryPart M p.rest where
  incl := p.restIncl
  isPL_incl := p.isPL_restIncl
  incl_injective := p.restIncl_injective
  exists_rest := ⟨Y, p.incl, p.isPL_incl, p.incl_injective, p.closure_compl_range_restIncl.symm⟩

theorem range_restIncl_flip : range p.flip.restIncl = range p.incl :=
  p.flip.range_restIncl.trans p.closure_compl_range_restIncl

theorem partSet_flip_flip : p.flip.flip.partSet = p.partSet :=
  (image_eq_range _).symm.trans ((congrArg _ p.range_restIncl_flip).trans (image_eq_range _))

/-- The points that belong to a part of the boundary and to the rest. -/
theorem mem_rimSet_partSet_iff {x : Fin M.ambientDim → ℝ} :
    x ∈ rimSet k p.partSet ↔ x ∈ p.partSet ∧ x ∈ p.flip.partSet := by
  obtain ⟨ι, -, -, hι⟩ := p.exists_corner
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := rimSet_subset _ h
    obtain ⟨z, rfl⟩ := p.mem_rimSet_partSet.1 h
    exact ⟨⟨_, rfl⟩, ι z, congrArg (fun b ↦ (M.incl b).1) ((hι _ _).2 ⟨z, rfl, rfl⟩)⟩
  · rintro ⟨⟨y, rfl⟩, x, hx⟩
    obtain ⟨z, -, rfl⟩ := (hι x y).1 (M.incl_injective (Subtype.ext hx))
    exact p.mem_rimSet_partSet.2 ⟨z, rfl⟩

theorem mem_boundary_collar {q : Fin (M.ambientDim + 1) → ℝ} :
    q ∈ (p.collar .unit 0 (.inl rfl)).boundary.carrier ↔
      q 0 = 0 ∧ Fin.tail q ∈ p.flip.partSet ∨ q 0 = 1 ∧ Fin.tail q ∈ p.partSet ∨
        q 0 ∈ Icc 0 1 ∧ Fin.tail q ∈ p.partSet ∧ Fin.tail q ∈ p.flip.partSet := by
  have h1 : (0 : ℝ) + 1 - 0 = 1 := by norm_num
  have h (hq : q ∈ (p.collar .unit 0 (.inl rfl)).carrier) :=
    (p.isLocallyCube_collar (J := .unit) (.inl rfl) hq).2.trans (or_congr_right
      (or_congr (and_congr_left' h1.congr_right) (and_congr_right' p.mem_rimSet_partSet_iff)))
  refine ⟨fun hq ↦ (h (boundarySet_subset _ hq)).1 hq, fun hq ↦ (h ?_).2 hq⟩
  rcases hq with ⟨h0, x, hx⟩ | ⟨h0, hq⟩ | ⟨h0, hq, -⟩
  · exact .inl ⟨h0, hx ▸ (M.incl _).2⟩
  · exact .inr ⟨h0 ▸ right_mem_Icc.2 zero_le_one, hq⟩
  · exact .inr ⟨h0, hq⟩

theorem mem_withCollar {q : Fin (M.ambientDim + 2) → ℝ} :
    q ∈ (withCollar (p.collar .unit 0 (.inl rfl)) .unit).carrier ↔
      IsOver (Fin.tail (Fin.tail q) ∈ p.partSet) (Fin.tail (Fin.tail q) ∈ p.flip.partSet)
        (Fin.tail (Fin.tail q) ∈ M.carrier) (q 0, q 1) :=
  or_congr Iff.rfl (and_congr_right' (.trans
    ⟨fun ⟨b, hb⟩ ↦ Set.mem_of_eq_of_mem hb.symm b.2, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩ p.mem_boundary_collar))

/-- The boundary points of a manifold with an external collar on the rest of its boundary become
boundary points of the manifold with an external collar on the part. -/
theorem exists_homeo_flip_boundary :
    ∃ e : (p.flip.collar .unit 0 (.inl rfl)).Homeo (p.collar .unit 0 (.inl rfl)),
      ∀ q ∈ range (p.flip.collar .unit 0 (.inl rfl)).incl,
        (p.collarHeight (e q)).1 = 1 - (p.flip.collarHeight q).1 ∧
          collarProj (e q) = collarProj q := by
  obtain ⟨e₁, h₁⟩ := exists_homeo_withCollar (p.flip.collar .unit 0 (.inl rfl)) .unit
  obtain ⟨e₂, h₂⟩ := exists_homeo_withCollar (p.collar .unit 0 (.inl rfl)) .unit
  let Θ := planeHomeo M.ambientDim isPLOn_cornerFlip isPLOn_cornerFlip involutive_cornerFlip
    involutive_cornerFlip
  let θ : (withCollar (p.flip.collar .unit 0 (.inl rfl)) .unit).Homeo
      (withCollar (p.collar .unit 0 (.inl rfl)) .unit) :=
    Θ.restrict (subset_univ _) (subset_univ _) fun q ↦
      (p.flip.mem_withCollar.trans (p.partSet_flip_flip ▸ isOver_cornerFlip_iff.symm)).trans
        (p.mem_withCollar (q := (Θ q).1)).symm
  refine ⟨(e₁.symm.trans θ).trans e₂, ?_⟩
  rintro _ ⟨b, rfl⟩
  have hb : cornerFlip (1, (p.flip.collarHeight (Manifold.incl _ b)).1) =
      (1, 1 - (p.flip.collarHeight (Manifold.incl _ b)).1) :=
    cornerFlip_one (p.flip.collarHeight (Manifold.incl _ b)).2
  obtain ⟨b', hb'⟩ := ((θ (collarMap _ _ (Manifold.cylinderEnd _ _ b))).2.resolve_left fun h ↦
    one_ne_zero ((congrArg Prod.fst hb).symm.trans h.1)).2
  have h3 : θ (collarMap _ _ (Manifold.cylinderEnd _ _ b)) =
      collarMap _ _ (Manifold.cylinderEnd _ _ b') :=
    collar_ext (congrArg Prod.fst hb) (Subtype.ext hb'.symm)
  have h4 : ((e₁.symm.trans θ).trans e₂) (Manifold.incl _ b) = Manifold.incl _ b' := by
    rw [PLHomeo.trans_apply, PLHomeo.trans_apply, ← h₁, PLHomeo.symm_apply_apply, h3, h₂]
  rw [h4]
  exact ⟨(congrFun hb' (0 : Fin (M.ambientDim + 1))).trans (congrArg Prod.snd hb),
    Subtype.ext (funext fun i ↦ congrFun hb' i.succ)⟩

theorem base_flip_mem_range_incl (y : Y) :
    p.flip.base .unit (.inl rfl) (M.incl (p.incl y)) ∈ range (Manifold.incl _) := by
  obtain ⟨x, hx⟩ := p.range_restIncl_flip.superset ⟨y, rfl⟩
  exact hx ▸ p.flip.mem_range_collar_right_incl.2 (.inl ⟨x, rfl⟩)

/-- **A manifold with an external collar on a part of its boundary is homeomorphic to the manifold
with an external collar on the rest.** -/
theorem exists_homeo_flip :
    ∃ e : (p.flip.collar .unit 0 (.inl rfl)).Homeo (p.collar .unit 0 (.inl rfl)),
      (∀ x, e (p.flip.collarCylinder .unit (.inl rfl) (p.rest.cylinderEnd .unit x)) =
        p.collarRest .unit (.inl rfl) x) ∧
      (∀ y, e (p.flip.base .unit (.inl rfl) (M.incl (p.incl y))) =
        p.collarCylinder .unit (.inl rfl) (Y.cylinderEnd .unit y)) ∧
      ∀ ι : Y.bdry → p.rest, (∀ y, p.restIncl (ι y) = p.incl (Y.bdryIncl y)) →
        ∀ s t : OneBall.unit.carrier, s.1 + t.1 = 1 → ∀ y,
          e (p.flip.collarCylinder .unit (.inl rfl) (Manifold.slice _ s (ι y))) =
            p.collarCylinder .unit (.inl rfl) (Y.cylinderSide .unit (Manifold.slice _ t y)) := by
  obtain ⟨e, he⟩ := p.exists_homeo_flip_boundary
  refine ⟨e, fun x ↦ ?_, fun y ↦ ?_, fun ι hι s t h y ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := he _ (p.flip.mem_range_collar_right_incl.2 (.inr (.inl ⟨x, rfl⟩)))
    exact collar_ext (h1.trans (sub_self 1)) h2
  · obtain ⟨h1, h2⟩ := he _ (p.base_flip_mem_range_incl y)
    exact collar_ext (h1.trans (sub_zero 1)) h2
  · obtain ⟨h1, h2⟩ := he (p.flip.collarCylinder .unit (.inl rfl) (Manifold.slice _ s (ι y)))
      (Manifold.mem_range_incl.2 (p.flip.mem_boundary_collar.2 (.inr (.inr ⟨s.2, ⟨ι y, rfl⟩,
        p.partSet_flip_flip.superset ⟨_, congrArg (fun b ↦ (M.incl b).1) (hι y).symm⟩⟩))))
    exact collar_ext (h1.trans (sub_eq_of_eq_add' h.symm)) (h2.trans (congrArg M.incl (hι y)))

end PLBlob.BoundaryPart

end
