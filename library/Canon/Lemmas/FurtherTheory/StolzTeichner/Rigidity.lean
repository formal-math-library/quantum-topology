import Canon.Lemmas.FurtherTheory.StolzTeichner.GlobalFunctions
import Canon.Lemmas.FurtherTheory.StolzTeichner.OddCoordinates
import Canon.Lemmas.FurtherTheory.StolzTeichner.Subfamily

/-!
# Rigidity of the isometries of the super Euclidean plane

An isometry of the plane over a supermanifold `S` that fixes the coordinates of a chart near a point
is the identity near the image of this point in `S`.  Hence coordinates that are, near each point,
isometric to a chart with connected fibres are obtained from it by one isometry over `S`.

## Main results

* `FurtherTheory.PlaneIsometry.exists_restrict_eq_one`: the first statement.
* `FurtherTheory.PlaneChart.IsOpenEmbedding.existsUnique_isometry`: the second one.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

/-- The constant point `w` of the plane. -/
def PlanePoint.const (M : CSManifold.{u}) (U : Opens M.space) (w : ℂ) : PlanePoint M U where
  z := algebraMap ℂ _ w
  zbar := algebraMap ℂ _ (starRingEnd ℂ w)
  θ := 0
  parity_z := by rw [Algebra.algebraMap_eq_smul_one, (M.functions U).parity_smul, map_one]
  parity_zbar := by rw [Algebra.algebraMap_eq_smul_one, (M.functions U).parity_smul, map_one]
  parity_θ := by rw [map_zero, neg_zero]
  conj _ hx := ⟨w, M.hasValue_algebraMap hx w, M.hasValue_algebraMap hx _⟩

/-- A function of square one is, near each point, one or minus one. -/
theorem CSManifold.exists_restrict_eq_or {M : CSManifold.{u}} {U : Opens M.space}
    {a : M.functions U} (h : a ^ 2 = 1) {x : M.space} (hx : x ∈ U) :
    ∃ (V : Opens M.space) (hV : V ≤ U), x ∈ V ∧ (M.restrict hV a = 1 ∨ M.restrict hV a = -1) := by
  obtain ⟨φ, hφ⟩ := M.exists_value hx
  have key : ∀ b : M.functions U, b ^ 2 = 1 → φ b = 1 → ∃ (V : Opens M.space) (hV : V ≤ U),
      x ∈ V ∧ M.restrict hV b = 1 := fun b hb hb' => by
    have hv : M.HasValue (b + 1) x 2 := (hφ _ _).2 (by rw [map_add, hb', map_one]; norm_num)
    obtain ⟨V, hV, hxV, hu⟩ := hv.exists_isUnit two_ne_zero
    refine ⟨V, hV, hxV, sub_eq_zero.1 (hu.mul_right_eq_zero.1 ?_)⟩
    have : (b + 1) * (b - 1) = 0 := by
      rw [← sub_eq_zero.2 hb]
      noncomm_ring
    have := congrArg (M.restrict hV).toAlgHom this
    rwa [map_mul, map_sub, map_one, map_zero] at this
  have hs : φ a ^ 2 = 1 := by rw [← map_pow, h, map_one]
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans hs) with h1 | h1
  · obtain ⟨V, hV, hxV, e⟩ := key a h h1
    exact ⟨V, hV, hxV, .inl e⟩
  · obtain ⟨V, hV, hxV, e⟩ := key (-a) (by rwa [neg_sq]) (by rw [map_neg, h1, neg_neg])
    exact ⟨V, hV, hxV,
      .inr (neg_eq_iff_eq_neg.1 ((map_neg (M.restrict hV).toAlgHom a).symm.trans e))⟩

/-- The odd coordinate of a chart does not vanish on an open set with points. -/
theorem PlaneChart.IsOpenEmbedding.restrict_ne_zero {M S : CSManifold.{0}} {p : Hom M S}
    {c : PlaneChart M} (hc : c.IsOpenEmbedding p) {W : Opens M.space} (hW : W ≤ c.domain)
    {y : M.space} (hy : y ∈ W) : M.restrict hW c.coords.θ ≠ 0 := fun h => by
  obtain ⟨t, ht⟩ := S.locallyTrivial (p y)
  obtain ⟨D, hD, g, hg, hgp, hgc⟩ := hc.exists_model t
  have hr := hg.isOpenEmbedding.2
  obtain ⟨x, rfl⟩ : y ∈ range g := hr.ge ⟨hW hy, ht⟩
  have e : (planeDomain _ D).restrict (le_top : Opens.comap g.toContinuousMap W ≤ ⊤)
      (oddCoord (Fin.last _)) = 0 := by
    have e := congrArg (fun m => (planeDomain _ D).restrict (OrderHomClass.mono
      (Opens.comap g.toContinuousMap) hW) (PlanePoint.θ m)) hgc
    refine ((planeDomain _ D).restrict_restrict _ _ _).symm.trans (e.symm.trans ?_)
    exact (g.pullback_restrict hW _).symm.trans
      ((congrArg _ h).trans (map_zero (g.pullback W).toAlgHom))
  have h' : (Pi.single (Fin.last _) 1 : Fin (_ + 1) → ℂ) = 0 :=
    ExteriorAlgebra.ι_leftInverse.injective
      ((congrFun (congrArg Subtype.val e) ⟨x.1, x, hy, rfl⟩).trans (map_zero _).symm)
  simpa using congrFun h' (Fin.last _)

namespace PlaneIsometry

variable {M S : CSManifold.{u}} {U : Opens M.space}

theorem eq_one_of_fixes {A : Type*} [Ring A] [Algebra ℂ A] {a b : A} {c c' : ℂ} (h : c ≠ c')
    (e : a + b * algebraMap ℂ A c = algebraMap ℂ A c)
    (e' : a + b * algebraMap ℂ A c' = algebraMap ℂ A c') : b = 1 ∧ a = 0 := by
  have hb : b * algebraMap ℂ A (c - c') = algebraMap ℂ A (c - c') := by
    have := congrArg₂ (· - ·) e e'
    rwa [add_sub_add_left_eq_sub, ← mul_sub, ← map_sub] at this
  have hb' : b = 1 := by
    have := congrArg (· * algebraMap ℂ A (c - c')⁻¹) hb
    rwa [mul_assoc, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.2 h), map_one, mul_one] at this
  exact ⟨hb', by rwa [hb', one_mul, add_eq_right] at e⟩

/-- An isometry that fixes two constant points is a rotation by an element of square one. -/
theorem shift_eq_origin {g : PlaneIsometry M U} {w w' : ℂ} (h : w ≠ w')
    (e : g.act (.const M U w) = .const M U w) (e' : g.act (.const M U w') = .const M U w') :
    g.shift = .origin ∧ (g.spin : M.functions U) ^ 2 = 1 := by
  have h₁ := eq_one_of_fixes h (congrArg PlanePoint.z e) (congrArg PlanePoint.z e')
  have key : ∀ w, g.act (.const M U w) = .const M U w → g.shift.θ = 0 ∧
      g.shift.zbar + ↑g.spin⁻¹ ^ 2 * algebraMap ℂ _ (starRingEnd ℂ w) =
        algebraMap ℂ _ (starRingEnd ℂ w) := fun w e => by
    have h₂ : g.shift.θ + ↑g.spin⁻¹ * 0 = 0 := congrArg PlanePoint.θ e
    rw [mul_zero, add_zero] at h₂
    have h₃ : g.shift.zbar + ↑g.spin⁻¹ ^ 2 * algebraMap ℂ _ (starRingEnd ℂ w) +
      g.shift.θ * (↑g.spin⁻¹ * 0) = algebraMap ℂ _ (starRingEnd ℂ w) := congrArg PlanePoint.zbar e
    rw [h₂, zero_mul, add_zero] at h₃
    exact ⟨h₂, h₃⟩
  exact ⟨PlanePoint.ext h₁.2 (eq_one_of_fixes (star_injective.ne h) (key _ e).2 (key _ e').2).2
    (key _ e).1, h₁.1⟩

/-- An isometry that fixes the coordinates of a chart near a point is the identity near the image
of the point. -/
theorem exists_restrict_eq_one {M S : CSManifold.{0}} {p : Hom M S} {c : PlaneChart M}
    (hc : c.IsOpenEmbedding p) {V : Opens S.space} {g : PlaneIsometry S V} {W : Opens M.space}
    (hW : W ≤ c.domain) (hV : W ≤ Opens.comap p.toContinuousMap V) {y : M.space} (hy : y ∈ W)
    (h : (g.along p hV).act (c.coords.restrict hW) = c.coords.restrict hW) :
    ∃ (V' : Opens S.space) (h' : V' ≤ V), p y ∈ V' ∧ g.restrict h' = 1 := by
  have hP := hc.isOpenEmbedding_position.isOpenMap _ (W.2.preimage continuous_subtype_val)
  obtain ⟨w₀, hw₀⟩ := exists_hasValue (hW hy) c.coords.z
  have hmem : (p y, w₀) ∈ c.position p '' {y | y.1 ∈ W} :=
    ⟨⟨y, hW hy⟩, hy, c.position_eq ⟨y, hW hy⟩ hw₀⟩
  obtain ⟨A, B, hA, hB, hyA, hwB, hAB⟩ := isOpen_prod_iff.1 hP _ _ hmem
  let V₁ : Opens S.space := ⟨A, hA⟩
  have hs : ∀ w ∈ B, ∃ k : Hom (S.sub V₁) M, (∀ t, k t ∈ W) ∧ p.comp k = S.incl V₁ ∧
      c.coords.pullback k = (PlanePoint.const (S.sub V₁) ⊤ w).restrict le_top := fun w hw => by
    obtain ⟨k, hk, ⟨-, hk', hk''⟩, -⟩ := hc.existsUnique_hom (U := W) (T := S.sub V₁)
      (f := S.incl V₁) (m := .const _ ⊤ w) fun t => by
        obtain ⟨x, hx, hxw⟩ := hAB (mk_mem_prod t.2 hw)
        obtain ⟨w', hw'⟩ := exists_hasValue x.2 c.coords.z
        rw [c.position_eq x hw', Prod.mk.injEq] at hxw
        exact ⟨x.1, hx, x.2, hxw.1, w, hxw.2 ▸ hw', hasValue_algebraMap _ (U := ⊤) trivial w⟩
    exact ⟨k, hk, hk', hk''⟩
  have hle : (⊤ : Opens V₁) ≤ Opens.comap (S.incl V₁).toContinuousMap V := fun t _ => by
    obtain ⟨x, hx, hxw⟩ := hAB (mk_mem_prod t.2 hwB)
    have h : p x.1 = t.1 := congrArg Prod.fst hxw
    change t.1 ∈ V
    exact h ▸ hV hx
  have hfix : ∀ w ∈ B, (g.along (S.incl V₁) hle).act (.const _ ⊤ w) = .const _ ⊤ w := fun w hw => by
    obtain ⟨k, hk, hk', hk''⟩ := hs w hw
    have e := congrArg (fun m => (PlanePoint.pullback m k).restrict (top_le_comap hk)) h
    have e' : ((c.coords.restrict hW).pullback k).restrict (top_le_comap hk) = .const _ ⊤ w := by
      rw [PlanePoint.restrict_pullback, hk'']
      refine (PlanePoint.restrict_restrict _ _ _).trans ?_
      exact PlanePoint.ext ((S.sub V₁).restrict_refl _ _) ((S.sub V₁).restrict_refl _ _)
        ((S.sub V₁).restrict_refl _ _)
    have key : ∀ (j : Hom (S.sub V₁) S) (hj : ⊤ ≤ Opens.comap j.toContinuousMap V), j = p.comp k →
        g.along j hj = (g.along p hV).along k (top_le_comap hk) := by
      rintro _ hj rfl
      exact (along_along k p hV _ g).symm
    rw [key _ hle hk'.symm, ← e', along_act]
    exact e
  obtain ⟨w₁, hw₁, hne⟩ := (infinite_of_mem_nhds w₀ (hB.mem_nhds hwB)).nontrivial.exists_ne w₀
  obtain ⟨hshift, hspin⟩ := shift_eq_origin hne (hfix _ hw₁) (hfix _ hwB)
  obtain ⟨V₂, hV₂, hyV, hsign⟩ :=
    exists_restrict_eq_or (M := S.sub V₁) hspin (x := ⟨p y, hyA⟩) trivial
  have h' : subImage V₂ ≤ V := by
    rintro _ ⟨t, -, rfl⟩
    exact hle (x := t) trivial
  have hr : ∀ a, S.restrict h' a = (S.sub V₁).restrict hV₂ ((S.sub V₁).restrict hle
      ((S.incl V₁).pullback V a)) := fun a =>
    ((congrArg _ (S.restrict_restrict _ _ _)).trans (S.restrict_restrict _ _ _)).symm
  have hs : (g.restrict h').shift = .origin := by
    have e := congrArg (PlanePoint.restrict · hV₂) hshift
    have h0 := map_zero ((S.sub V₁).restrict hV₂).toAlgHom
    exact PlanePoint.ext ((hr _).trans ((congrArg PlanePoint.z e).trans h0))
      ((hr _).trans ((congrArg PlanePoint.zbar e).trans h0))
      ((hr _).trans ((congrArg PlanePoint.θ e).trans h0))
  refine ⟨subImage V₂, h', ⟨_, hyV, rfl⟩,
    PlaneIsometry.ext hs (Units.ext ((hr _).trans (hsign.resolve_right fun hn => ?_)))⟩
  have hn' : (g.restrict h').spin = -1 := Units.ext ((hr _).trans hn)
  have hi : (g.restrict h').spin⁻¹ = -1 :=
    inv_eq_of_mul_eq_one_left (by rw [hn', neg_mul_neg, one_mul])
  let W' : Opens M.space := W ⊓ Opens.comap p.toContinuousMap (subImage V₂)
  have e := congrArg (fun m => (PlanePoint.restrict m (inf_le_left : W' ≤ W))) h
  simp only [act_restrict, restrict_along, PlanePoint.restrict_restrict] at e
  rw [← along_restrict p h' (W := W') inf_le_right] at e
  let r := ((M.restrict (inf_le_right : W' ≤ _)).comp (p.pullback (subImage V₂))).toAlgHom
  have e' : r (g.restrict h').shift.θ + r ↑(g.restrict h').spin⁻¹ *
      M.restrict (inf_le_left.trans hW : W' ≤ c.domain) c.coords.θ =
        M.restrict (inf_le_left.trans hW) c.coords.θ := congrArg PlanePoint.θ e
  rw [hs, hi, Units.val_neg, Units.val_one, map_neg, map_one, show r PlanePoint.origin.θ = 0 from
    map_zero r, zero_add, neg_one_mul] at e'
  exact hc.restrict_ne_zero (inf_le_left.trans hW) (show y ∈ W' from ⟨hy, _, hyV, rfl⟩)
    (eq_zero_of_eq_neg e'.symm)

end PlaneIsometry

namespace PlaneChart

/-- Near the point `y` the isometry `g` sends the coordinates `c` to `c'`. -/
def SendsAt {M S : CSManifold.{u}} (p : Hom M S) (c c' : PlaneChart M) {V : Opens S.space}
    (g : PlaneIsometry S V) (y : M.space) : Prop :=
  ∃ (W : Opens M.space) (h : W ≤ c.domain) (h' : W ≤ c'.domain)
    (hV : W ≤ Opens.comap p.toContinuousMap V),
    y ∈ W ∧ c'.coords.restrict h' = (g.along p hV).act (c.coords.restrict h)

variable {M S : CSManifold.{0}} {p : Hom M S} {c c' : PlaneChart M} {V V' : Opens S.space}
  {g : PlaneIsometry S V} {g' : PlaneIsometry S V'} {y : M.space}

/-- The isometry that sends one chart to another is unique near the image of each point. -/
theorem SendsAt.unique (hc : c.IsOpenEmbedding p) (h : SendsAt p c c' g y)
    (h' : SendsAt p c c' g' y) : ∃ (V₂ : Opens S.space) (h : V₂ ≤ V) (h' : V₂ ≤ V'),
      p y ∈ V₂ ∧ g.restrict h = g'.restrict h' := by
  obtain ⟨W, hW, hW', hV, hy, e⟩ := h
  obtain ⟨X, hX, hX', hV', hy', e'⟩ := h'
  have hWX : W ⊓ X ≤ Opens.comap p.toContinuousMap (V ⊓ V') := fun x hx => ⟨hV hx.1, hV' hx.2⟩
  have e₁ := congrArg (PlanePoint.restrict · (inf_le_left : W ⊓ X ≤ W)) e
  have e₂ := congrArg (PlanePoint.restrict · (inf_le_right : W ⊓ X ≤ X)) e'
  simp only [PlaneIsometry.act_restrict, PlanePoint.restrict_restrict,
    PlaneIsometry.restrict_along] at e₁ e₂
  obtain ⟨V₂, hV₂, hyV, hk⟩ := PlaneIsometry.exists_restrict_eq_one hc (inf_le_left.trans hW) hWX
    (g := (g'.restrict inf_le_right)⁻¹ * g.restrict inf_le_left) ⟨hy, hy'⟩ (by
      rw [PlaneIsometry.along_mul, PlaneIsometry.mul_act, PlaneIsometry.along_inv,
        PlaneIsometry.along_restrict, PlaneIsometry.along_restrict, ← e₁, e₂,
        ← PlaneIsometry.mul_act, inv_mul_cancel, PlaneIsometry.one_act])
  refine ⟨V₂, hV₂.trans inf_le_left, hV₂.trans inf_le_right, hyV, ?_⟩
  rw [PlaneIsometry.restrict_mul, PlaneIsometry.restrict_inv, PlaneIsometry.restrict_restrict,
    PlaneIsometry.restrict_restrict, inv_mul_eq_one] at hk
  exact hk.symm

theorem SendsAt.congr (h : SendsAt p c c' g y) {V₂ : Opens S.space} (hV : V₂ ≤ V) (hV' : V₂ ≤ V')
    (hy : p y ∈ V₂) (e : g.restrict hV = g'.restrict hV') : SendsAt p c c' g' y := by
  obtain ⟨W, hW, hW', hWV, hyW, e'⟩ := h
  let W' : Opens M.space := W ⊓ Opens.comap p.toContinuousMap V₂
  refine ⟨W', inf_le_left.trans hW, inf_le_left.trans hW', fun x hx => hV' hx.2, ⟨hyW, hy⟩, ?_⟩
  have e₁ := congrArg (PlanePoint.restrict · (inf_le_left : W' ≤ W)) e'
  simp only [PlaneIsometry.act_restrict, PlanePoint.restrict_restrict,
    PlaneIsometry.restrict_along] at e₁
  rw [e₁, ← PlaneIsometry.along_restrict p hV inf_le_right, e, PlaneIsometry.along_restrict]

end PlaneChart

/-- Isometries of the plane over the sets of an open cover that agree on intersections come from an
isometry. -/
theorem PlaneIsometry.exists_glue {M : CSManifold.{u}} {ι : Type u} {U : Opens M.space}
    {W : ι → Opens M.space} (hW : ∀ i, W i ≤ U) (hU : ∀ x ∈ U, ∃ i, x ∈ W i)
    (g : ∀ i, PlaneIsometry M (W i))
    (h : ∀ i j, (g i).restrict (inf_le_left : W i ⊓ W j ≤ W i) = (g j).restrict inf_le_right) :
    ∃ g' : PlaneIsometry M U, ∀ i, g'.restrict (hW i) = g i := by
  have key : ∀ f : ∀ {V : Opens M.space}, PlaneIsometry M V → M.functions V,
      (∀ {V V' : Opens M.space} (hV : V ≤ V') (k : PlaneIsometry M V'),
        f (k.restrict hV) = M.restrict hV (f k)) →
        ∃ a : M.functions U, ∀ i, M.restrict (hW i) a = f (g i) := fun f hf =>
    (existsUnique_glue hW hU (fun i => f (g i)) fun i j => by
      rw [← hf, ← hf, h]).exists
  have hu : ∀ {a b : M.functions U}, (∀ i, M.restrict (hW i) a = M.restrict (hW i) b) → a = b :=
    fun hab => M.eq_of_locally_eq fun x hx => let ⟨i, hi⟩ := hU x hx; ⟨W i, hW i, hi, hab i⟩
  obtain ⟨z, hz⟩ := key (fun k => k.shift.z) fun _ _ => rfl
  obtain ⟨zbar, hzbar⟩ := key (fun k => k.shift.zbar) fun _ _ => rfl
  obtain ⟨θ, hθ⟩ := key (fun k => k.shift.θ) fun _ _ => rfl
  obtain ⟨v, hv⟩ := key (fun k => k.spin) fun _ _ => rfl
  obtain ⟨v', hv'⟩ := key (fun k => ↑k.spin⁻¹) fun _ _ => rfl
  have hp : ∀ {a : M.functions U} {f : ∀ i, M.functions (W i)}, (∀ i, M.restrict (hW i) a = f i) →
      (∀ i, (M.functions (W i)).parity (f i) = f i) → (M.functions U).parity a = a :=
    fun ha hf => hu fun i => by rw [(M.restrict (hW i)).map_parity, ha, hf]
  have h1 : ∀ i, M.restrict (hW i) 1 = 1 := fun i => map_one (M.restrict (hW i)).toAlgHom
  exact ⟨{
    shift :=
      { z := z
        zbar := zbar
        θ := θ
        parity_z := hp hz fun i => (g i).shift.parity_z
        parity_zbar := hp hzbar fun i => (g i).shift.parity_zbar
        parity_θ := hu fun i => by
          rw [(M.restrict (hW i)).map_parity, hθ, (g i).shift.parity_θ, map_neg, hθ]
        conj := fun x hx => by
          obtain ⟨i, hi⟩ := hU x hx
          obtain ⟨c, hc, hc'⟩ := (g i).shift.conj x hi
          rw [← hz i, CSManifold.hasValue_restrict_iff (hW i) hi] at hc
          rw [← hzbar i, CSManifold.hasValue_restrict_iff (hW i) hi] at hc'
          exact ⟨c, hc, hc'⟩ }
    spin := ⟨v, v', hu fun i => by rw [map_mul, hv, hv', Units.mul_inv, h1],
      hu fun i => by rw [map_mul, hv, hv', Units.inv_mul, h1]⟩
    parity_spin := hp hv fun i => (g i).parity_spin
    norm_spin := fun x hx => by
      obtain ⟨i, hi⟩ := hU x hx
      obtain ⟨c, hc, hc'⟩ := (g i).norm_spin x hi
      rw [← hv i, CSManifold.hasValue_restrict_iff (hW i) hi] at hc'
      exact ⟨c, hc, hc'⟩ },
    fun i => PlaneIsometry.ext (PlanePoint.ext (hz i) (hzbar i) (hθ i)) (Units.ext (hv i))⟩

theorem PlaneIsometry.eq_of_locally_eq {M : CSManifold.{u}} {U : Opens M.space}
    {g g' : PlaneIsometry M U} (h : ∀ x ∈ U, ∃ (V : Opens M.space) (hV : V ≤ U), x ∈ V ∧
      g.restrict hV = g'.restrict hV) : g = g' := by
  have key : ∀ f : ∀ {V : Opens M.space}, PlaneIsometry M V → M.functions V,
      (∀ {V V' : Opens M.space} (hV : V ≤ V') (k : PlaneIsometry M V'),
        f (k.restrict hV) = M.restrict hV (f k)) → f g = f g' := fun f hf =>
    M.eq_of_locally_eq fun x hx => let ⟨V, hV, hxV, e⟩ := h x hx
      ⟨V, hV, hxV, by rw [← hf, ← hf, e]⟩
  exact PlaneIsometry.ext (PlanePoint.ext (key (fun k => k.shift.z) fun _ _ => rfl)
    (key (fun k => k.shift.zbar) fun _ _ => rfl) (key (fun k => k.shift.θ) fun _ _ => rfl))
    (Units.ext (key (fun k => k.spin) fun _ _ => rfl))

theorem PlanePoint.eq_of_locally_eq {M : CSManifold.{u}} {U : Opens M.space} {m m' : PlanePoint M U}
    (h : ∀ x ∈ U, ∃ (V : Opens M.space) (hV : V ≤ U), x ∈ V ∧ m.restrict hV = m'.restrict hV) :
    m = m' :=
  PlanePoint.ext
    (M.eq_of_locally_eq fun x hx => let ⟨V, hV, hxV, e⟩ := h x hx; ⟨V, hV, hxV, congrArg z e⟩)
    (M.eq_of_locally_eq fun x hx => let ⟨V, hV, hxV, e⟩ := h x hx; ⟨V, hV, hxV, congrArg zbar e⟩)
    (M.eq_of_locally_eq fun x hx => let ⟨V, hV, hxV, e⟩ := h x hx; ⟨V, hV, hxV, congrArg θ e⟩)

/-- Let an open set `U` in the domain of a chart have connected fibres over its image `V`.
Coordinates that are isometric to the chart near each point of `U` are obtained from it by exactly
one isometry over `V`. -/
theorem PlaneChart.IsOpenEmbedding.existsUnique_isometry {M S : CSManifold.{0}} {p : Hom M S}
    {c c' : PlaneChart M} (hc : c.IsOpenEmbedding p) {U : Opens M.space} (hU : U ≤ c.domain)
    {V : Opens S.space} (hUV : U ≤ Opens.comap p.toContinuousMap V)
    (hconn : ∀ s ∈ V, IsConnected {y | y ∈ U ∧ p y = s}) (h : ∀ y ∈ U, IsometricAt p c c' y) :
    ∃! g : PlaneIsometry S V, ∃ h : U ≤ c'.domain,
      g.Sends p hUV (c.coords.restrict hU) (c'.coords.restrict h) := by
  have hsend : ∀ y ∈ U, ∃ (V' : Opens S.space) (g : PlaneIsometry S V') (W : Opens M.space),
      y ∈ W ∧ W ≤ c.domain ∧ W ≤ Opens.comap p.toContinuousMap V' ∧
        ∀ x ∈ W, SendsAt p c c' g x := fun y hy => by
    obtain ⟨V', g, W, hW, hW', hV, hyW, e⟩ := h y hy
    exact ⟨V', g, W, hyW, hW, hV, fun x hx => ⟨W, hW, hW', hV, hx, PlaneIsometry.sends_iff.1 e⟩⟩
  have hfib : ∀ {V' : Opens S.space} (g : PlaneIsometry S V') {y y' : M.space}, y ∈ U → y' ∈ U →
      p y = p y' → SendsAt p c c' g y → SendsAt p c c' g y' := by
    intro V' g y y' hy hy' hyy
    refine (hconn (p y') (hUV hy')).isPreconnected.induction₂'
      (fun a b => SendsAt p c c' g a → SendsAt p c c' g b) (fun x hx => ?_)
      (fun _ _ _ _ _ _ h₁ h₂ h => h₂ (h₁ h)) ⟨hy, hyy⟩ ⟨hy', rfl⟩
    obtain ⟨V₁, g₁, W, hxW, -, -, hg₁⟩ := hsend x hx.1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (W.2.mem_nhds hxW)]
      with z hz hzW
    have key : ∀ a b, a ∈ W → b ∈ W → p a = p b → SendsAt p c c' g a → SendsAt p c c' g b :=
      fun a b ha hb hab hga => by
        obtain ⟨V₂, h₁, h₂, haV, e⟩ := hga.unique hc (hg₁ a ha)
        exact (hg₁ b hb).congr h₂ h₁ (hab ▸ haV) e.symm
    have e : p x = p z := hx.2.trans hz.2.symm
    exact ⟨key x z hxW hzW e, key z x hzW hxW e.symm⟩
  have hloc : ∀ s : V, ∃ (V' : Opens S.space) (_ : V' ≤ V) (g : PlaneIsometry S V'), s.1 ∈ V' ∧
      ∀ y ∈ U, p y ∈ V' → SendsAt p c c' g y := fun ⟨s, hs⟩ => by
    obtain ⟨y₀, hy₀, rfl⟩ := (hconn s hs).nonempty
    obtain ⟨V₀, g, W, hyW, hW, hV, hg⟩ := hsend y₀ hy₀
    let V' : Opens S.space := ⟨p '' (W ⊓ U : Opens M.space), hc.isOpen_image (inf_le_left.trans hW)⟩
    have h₀ : V' ≤ V₀ := image_subset_iff.2 fun x hx => hV hx.1
    refine ⟨V', image_subset_iff.2 fun x hx => hUV hx.2, g.restrict h₀, ⟨y₀, ⟨hyW, hy₀⟩, rfl⟩,
      fun y hy ⟨x, hx, hxy⟩ => ?_⟩
    exact (hfib g hx.2 hy hxy (hg x hx.1)).congr h₀ le_rfl ⟨x, hx, hxy⟩
      (g.restrict_restrict h₀ le_rfl).symm
  choose V' hV' g hsV hg using hloc
  have hun : ∀ {V₁ V₂ : Opens S.space} (g₁ : PlaneIsometry S V₁) (g₂ : PlaneIsometry S V₂), V₁ ≤ V →
      (∀ y ∈ U, p y ∈ V₁ → SendsAt p c c' g₁ y) → (∀ y ∈ U, p y ∈ V₂ → SendsAt p c c' g₂ y) →
        g₁.restrict (inf_le_left : V₁ ⊓ V₂ ≤ V₁) = g₂.restrict inf_le_right := by
    intro V₁ V₂ g₁ g₂ hV₁ h₁ h₂
    refine PlaneIsometry.eq_of_locally_eq fun s hs => ?_
    obtain ⟨y, hy, rfl⟩ := (hconn s (hV₁ hs.1)).nonempty
    obtain ⟨V₃, h₃, h₄, hyV, e⟩ := (h₁ y hy hs.1).unique hc (h₂ y hy hs.2)
    exact ⟨V₃, le_inf h₃ h₄, hyV, by rwa [PlaneIsometry.restrict_restrict,
      PlaneIsometry.restrict_restrict]⟩
  obtain ⟨k, hk⟩ := PlaneIsometry.exists_glue hV' (fun s hs => ⟨⟨s, hs⟩, hsV _⟩) g
    fun s s' => hun _ _ (hV' s) (hg s) (hg s')
  have hk' : ∀ y ∈ U, SendsAt p c c' k y := fun y hy =>
    (hg ⟨p y, hUV hy⟩ y hy (hsV _)).congr le_rfl (hV' _) (hsV _)
      (by rw [← hk, PlaneIsometry.restrict_restrict])
  have hdom : U ≤ c'.domain := fun y hy => let ⟨_, _, h, _, hyW, _⟩ := hk' y hy; h hyW
  refine ⟨k, ⟨hdom, PlaneIsometry.sends_iff.2 (PlanePoint.eq_of_locally_eq fun y hy => ?_)⟩,
    fun k' ⟨h', hk''⟩ => ?_⟩
  · obtain ⟨W, hW, hW', hV, hyW, e⟩ := hk' y hy
    have e' := congrArg (PlanePoint.restrict · (inf_le_left : W ⊓ U ≤ W)) e
    simp only [PlaneIsometry.act_restrict, PlanePoint.restrict_restrict,
      PlaneIsometry.restrict_along] at e'
    refine ⟨W ⊓ U, inf_le_right, ⟨hyW, hy⟩, ?_⟩
    rw [PlaneIsometry.act_restrict, PlanePoint.restrict_restrict, PlanePoint.restrict_restrict,
      PlaneIsometry.restrict_along, e']
  · have e := hun k' k le_rfl (fun y hy _ => ⟨U, hU, h', _, hy, PlaneIsometry.sends_iff.1 hk''⟩)
      fun y hy _ => hk' y hy
    exact PlaneIsometry.eq_of_locally_eq fun s hs => ⟨_, inf_le_left, ⟨hs, hs⟩, e⟩

end FurtherTheory

end
