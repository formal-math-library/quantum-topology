import Canon.Lemmas.FurtherTheory.StolzTeichner.WholePlane
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The group of isometries of the super Euclidean plane

The isometries of the plane over an open set of a supermanifold form a group, which acts on the
points of the plane.  Hence charts that are isometric near a point form an equivalence class, and
isometries of families can be composed.

## Main results

* `FurtherTheory.PlaneIsometry.sends_iff`: the relation `Sends` is the action.
* `FurtherTheory.PlaneChart.IsometricAt.symm`, `trans`, `pullback`.
* `FurtherTheory.EuclideanFamily.Isometry.comp`: the composite of two isometries.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold (hasValue_iff)

variable {M N S S' : CSManifold.{u}} {U V W : Opens M.space} {x : M.space}

namespace PlanePoint

/-- The origin of the plane. -/
def origin : PlanePoint M U where
  z := 0
  zbar := 0
  θ := 0
  parity_z := map_zero _
  parity_zbar := map_zero _
  parity_θ := by rw [map_zero, neg_zero]
  conj x hx := by
    obtain ⟨φ, hφ⟩ := M.exists_value hx
    exact ⟨0, (hφ _ _).2 (map_zero φ), (hφ _ _).2 (by rw [map_zero, map_zero])⟩

theorem restrict_refl (m : PlanePoint M U) : m.restrict le_rfl = m :=
  PlanePoint.ext (M.restrict_refl _ _) (M.restrict_refl _ _) (M.restrict_refl _ _)

theorem restrict_pullback {f : CSManifold.Hom M N} {U U' : Opens N.space} (h : U ≤ U')
    (h' : W ≤ Opens.comap f.toContinuousMap U) (m : PlanePoint N U') :
    ((m.restrict h).pullback f).restrict h' = (m.pullback f).restrict fun _ hx => h (h' hx) := by
  have e : ∀ a, M.restrict h' (f.pullback U (N.restrict h a)) =
      M.restrict (fun _ hx => h (h' hx)) (f.pullback U' a) := fun a => by
    rw [f.pullback_restrict, M.restrict_restrict]
  exact PlanePoint.ext (e _) (e _) (e _)

/-- The inverse of a point in the group of translations. -/
def neg (m : PlanePoint M U) : PlanePoint M U where
  z := -m.z
  zbar := -m.zbar
  θ := -m.θ
  parity_z := by rw [map_neg, m.parity_z]
  parity_zbar := by rw [map_neg, m.parity_zbar]
  parity_θ := by rw [map_neg, m.parity_θ]
  conj x hx := by
    obtain ⟨φ, hφ⟩ := M.exists_value hx
    obtain ⟨c, hc, hc'⟩ := m.conj x hx
    rw [hφ] at hc hc'
    exact ⟨-c, (hφ _ _).2 (by rw [map_neg, hc]), (hφ _ _).2 (by rw [map_neg, map_neg, hc'])⟩

end PlanePoint

namespace PlaneIsometry

instance : Mul (PlaneIsometry M U) :=
  ⟨mul⟩

theorem mul_act (g h : PlaneIsometry M U) (m : PlanePoint M U) :
    (g * h).act m = g.act (h.act m) := by
  have key : ∀ {a b : M.functions U}, (∀ x, a * x = x * a) → ∀ A B E X T Z : M.functions U,
      A + a ^ 2 * B + E * (a * X) + (b * a) ^ 2 * Z + (E + a * X) * (b * a * T) =
        A + a ^ 2 * (B + b ^ 2 * Z + X * (b * T)) + E * (a * (X + b * T)) := by
    intro a b ha A B E X T Z
    rw [(ha b).symm, Commute.mul_pow (ha b) 2, add_mul, mul_assoc a X,
      show X * (a * b * T) = a * (X * (b * T)) by rw [mul_assoc, ← mul_assoc X, ← ha, mul_assoc]]
    noncomm_ring
  have e : ∀ x : M.functions U, ↑g.spin⁻¹ * x = x * ↑g.spin⁻¹ := fun x =>
    (M.functions U).even_comm _ x g.parity_inv
  have hi : (↑(g * h).spin⁻¹ : M.functions U) = ↑h.spin⁻¹ * ↑g.spin⁻¹ :=
    congrArg Units.val (mul_inv_rev g.spin h.spin)
  refine PlanePoint.ext ?_ ?_ ?_
  · change g.shift.z + g.spin ^ 2 * h.shift.z + (g.spin * h.spin : M.functions U) ^ 2 * m.z =
      g.shift.z + g.spin ^ 2 * (h.shift.z + h.spin ^ 2 * m.z)
    rw [Commute.mul_pow ((M.functions U).even_comm _ h.spin g.parity_spin)]
    noncomm_ring
  · refine Eq.trans ?_ (key e _ _ _ _ _ _)
    rw [← hi]
    rfl
  · change g.shift.θ + ↑g.spin⁻¹ * h.shift.θ + ↑(g * h).spin⁻¹ * m.θ =
      g.shift.θ + ↑g.spin⁻¹ * (h.shift.θ + ↑h.spin⁻¹ * m.θ)
    rw [hi, ← e]
    noncomm_ring

instance : One (PlaneIsometry M U) where
  one :=
    { shift := .origin
      spin := 1
      parity_spin := map_one _
      norm_spin := fun x hx => by
        obtain ⟨φ, hφ⟩ := M.exists_value hx
        exact ⟨1, norm_one, (hφ _ _).2 (map_one φ)⟩ }

theorem one_act (m : PlanePoint M U) : (1 : PlaneIsometry M U).act m = m := by
  have h : (↑(1 : PlaneIsometry M U).spin⁻¹ : M.functions U) = 1 := congrArg Units.val inv_one
  refine PlanePoint.ext ?_ ?_ ?_
  · change 0 + (1 : M.functions U) ^ 2 * m.z = m.z
    noncomm_ring
  · change 0 + (↑(1 : PlaneIsometry M U).spin⁻¹ : M.functions U) ^ 2 * m.zbar + 0 * _ = m.zbar
    rw [h]
    noncomm_ring
  · change 0 + (↑(1 : PlaneIsometry M U).spin⁻¹ : M.functions U) * m.θ = m.θ
    rw [h]
    noncomm_ring

/-- The inverse rotation of an isometry. -/
def unrotate (g : PlaneIsometry M U) : PlaneIsometry M U where
  shift := .origin
  spin := g.spin⁻¹
  parity_spin := g.parity_inv
  norm_spin x hx := by
    obtain ⟨φ, v, hφ, hv, -, hi⟩ := g.exists_value hx
    exact ⟨starRingEnd ℂ v, by rw [Complex.norm_conj, hv], (hφ _ _).2 hi⟩

instance : Inv (PlaneIsometry M U) where
  inv g := { g.unrotate with shift := g.unrotate.act g.shift.neg }

theorem inv_act_shift (g : PlaneIsometry M U) : g⁻¹.act g.shift = .origin := by
  have h : (↑(g.spin⁻¹)⁻¹ : M.functions U) = g.spin := congrArg Units.val (inv_inv g.spin)
  have h' : g.spin * g.shift.θ * (g.spin * g.shift.θ) = 0 :=
    ComplexSuperalgebra.mul_self_of_odd _ (by
      rw [map_mul, g.parity_spin, g.shift.parity_θ, mul_neg])
  refine PlanePoint.ext ?_ ?_ ?_
  · change 0 + (↑g.spin⁻¹ : M.functions U) ^ 2 * -g.shift.z + ↑g.spin⁻¹ ^ 2 * g.shift.z = 0
    noncomm_ring
  · change 0 + (↑(g.spin⁻¹)⁻¹ : M.functions U) ^ 2 * -g.shift.zbar + 0 * _ +
      ↑(g.spin⁻¹)⁻¹ ^ 2 * g.shift.zbar +
        (0 + ↑(g.spin⁻¹)⁻¹ * -g.shift.θ) * (↑(g.spin⁻¹)⁻¹ * g.shift.θ) = 0
    rw [h, mul_neg _ g.shift.θ, zero_add, zero_add, zero_mul, neg_mul, h']
    noncomm_ring
  · change 0 + (↑(g.spin⁻¹)⁻¹ : M.functions U) * -g.shift.θ + ↑(g.spin⁻¹)⁻¹ * g.shift.θ = 0
    noncomm_ring

instance : Group (PlaneIsometry M U) :=
  Group.ofLeftAxioms (fun g h k => PlaneIsometry.ext (mul_act g h k.shift) (mul_assoc _ _ _))
    (fun g => PlaneIsometry.ext (one_act g.shift) (one_mul _))
    (fun g => PlaneIsometry.ext (g.inv_act_shift) (inv_mul_cancel _))

theorem along_act (f : CSManifold.Hom M N) {U : Opens N.space}
    (h : W ≤ Opens.comap f.toContinuousMap U) (g : PlaneIsometry N U) (m : PlanePoint N U) :
    (g.along f h).act ((m.pullback f).restrict h) = ((g.act m).pullback f).restrict h := by
  let r := ((M.restrict h).comp (f.pullback U)).toAlgHom
  refine PlanePoint.ext ?_ ?_ ?_
  · change r g.shift.z + r g.spin ^ 2 * r m.z = r (g.shift.z + g.spin ^ 2 * m.z)
    simp only [map_add, map_mul, map_pow]
  · change r g.shift.zbar + r ↑g.spin⁻¹ ^ 2 * r m.zbar + r g.shift.θ * (r ↑g.spin⁻¹ * r m.θ) =
      r (g.shift.zbar + ↑g.spin⁻¹ ^ 2 * m.zbar + g.shift.θ * (↑g.spin⁻¹ * m.θ))
    simp only [map_add, map_mul, map_pow]
  · change r g.shift.θ + r ↑g.spin⁻¹ * r m.θ = r (g.shift.θ + ↑g.spin⁻¹ * m.θ)
    simp only [map_add, map_mul]

theorem along_mul (f : CSManifold.Hom M N) {U : Opens N.space}
    (h : W ≤ Opens.comap f.toContinuousMap U) (g g' : PlaneIsometry N U) :
    (g * g').along f h = g.along f h * g'.along f h :=
  PlaneIsometry.ext (along_act f h g g'.shift).symm (map_mul (Units.map _) _ _)

theorem along_one (f : CSManifold.Hom M N) {U : Opens N.space}
    (h : W ≤ Opens.comap f.toContinuousMap U) : (1 : PlaneIsometry N U).along f h = 1 :=
  map_one (MonoidHom.mk' (along f h) (along_mul f h))

theorem along_inv (f : CSManifold.Hom M N) {U : Opens N.space}
    (h : W ≤ Opens.comap f.toContinuousMap U) (g : PlaneIsometry N U) :
    g⁻¹.along f h = (g.along f h)⁻¹ :=
  map_inv (MonoidHom.mk' (along f h) (along_mul f h)) g

theorem along_along {L : CSManifold.{u}} (f : CSManifold.Hom M N) (f' : CSManifold.Hom N L)
    {U : Opens L.space} {V : Opens N.space} (h : V ≤ Opens.comap f'.toContinuousMap U)
    (h' : W ≤ Opens.comap f.toContinuousMap V) (g : PlaneIsometry L U) :
    (g.along f' h).along f h' = g.along (f'.comp f) fun _ hx => h (h' hx) := by
  have e : ∀ a, M.restrict h' (f.pullback V (N.restrict h (f'.pullback U a))) =
      M.restrict (fun x hx => h (h' hx)) (f.pullback _ (f'.pullback U a)) := fun a => by
    rw [f.pullback_restrict, M.restrict_restrict]
  exact PlaneIsometry.ext (PlanePoint.ext (e _) (e _) (e _)) (Units.ext (e _))

theorem sends_iff {p : CSManifold.Hom M S} {U : Opens S.space} {g : PlaneIsometry S U}
    {h : W ≤ Opens.comap p.toContinuousMap U} {m m' : PlanePoint M W} :
    g.Sends p h m m' ↔ m' = (g.along p h).act m :=
  Iff.rfl

/-- The values of the coordinates after an isometry of the plane. -/
theorem Sends.hasValue {p : CSManifold.Hom M S} {V : Opens S.space} {g : PlaneIsometry S V}
    {W : Opens M.space} {hW : W ≤ Opens.comap p.toContinuousMap V} {m m' : PlanePoint M W}
    (h : g.Sends p hW m m') {x : M.space} (hx : x ∈ W) {a v w : ℂ}
    (ha : S.HasValue g.shift.z (p x) a) (hv : S.HasValue (g.spin : S.functions V) (p x) v)
    (hw : M.HasValue m.z x w) : M.HasValue m'.z x (a + v ^ 2 * w) := by
  obtain ⟨φ, hφ⟩ := M.exists_value hx
  have ha' := (ha.pullback p).restrict hW hx
  have hv' := (hv.pullback p).restrict hW hx
  rw [hφ] at ha' hv' hw ⊢
  obtain rfl := h
  change φ (M.restrict hW (p.pullback V g.shift.z) +
    M.restrict hW (p.pullback V g.spin) ^ 2 * m.z) = _
  rw [map_add, map_mul, map_pow, ha', hv', hw]

/-- The restriction of an isometry to a smaller open set. -/
def restrict (g : PlaneIsometry M U) (h : W ≤ U) : PlaneIsometry M W :=
  g.along (.id M) h

theorem restrict_refl (g : PlaneIsometry M U) : g.restrict le_rfl = g :=
  PlaneIsometry.ext g.shift.restrict_refl (Units.ext (M.restrict_refl _ _))

theorem sends_id_iff {g : PlaneIsometry M U} {m m' : PlanePoint M U} :
    g.Sends (.id M) le_rfl m m' ↔ m' = g.act m :=
  sends_iff.trans (iff_of_eq (congrArg (fun k => m' = act k m) g.restrict_refl))

theorem act_restrict (g : PlaneIsometry M U) (h : W ≤ U) (m : PlanePoint M U) :
    (g.act m).restrict h = (g.restrict h).act (m.restrict h) :=
  (along_act (.id M) h g m).symm

theorem along_restrict (f : CSManifold.Hom M N) {U V : Opens N.space} (h : V ≤ U)
    (h' : W ≤ Opens.comap f.toContinuousMap V) (g : PlaneIsometry N U) :
    (g.restrict h).along f h' = g.along f fun _ hx => h (h' hx) :=
  along_along f (.id N) h h' g

theorem restrict_restrict (g : PlaneIsometry M U) (h : V ≤ U) (h' : W ≤ V) :
    (g.restrict h).restrict h' = g.restrict (h'.trans h) :=
  along_along (.id M) (.id M) h h' g

theorem restrict_mul (g g' : PlaneIsometry M U) (h : V ≤ U) :
    (g * g').restrict h = g.restrict h * g'.restrict h :=
  along_mul (.id M) h g g'

theorem restrict_inv (g : PlaneIsometry M U) (h : V ≤ U) : g⁻¹.restrict h = (g.restrict h)⁻¹ :=
  along_inv (.id M) h g

theorem restrict_along (f : CSManifold.Hom M N) {U : Opens N.space} {W' : Opens M.space}
    (h : W ≤ Opens.comap f.toContinuousMap U) (h' : W' ≤ W) (g : PlaneIsometry N U) :
    (g.along f h).restrict h' = g.along f (h'.trans h) :=
  along_along (.id M) f h h' g

theorem Sends.pullback {p : CSManifold.Hom M S} {V : Opens S.space} {g : PlaneIsometry S V}
    {W : Opens M.space} {hW : W ≤ Opens.comap p.toContinuousMap V} {m m' : PlanePoint M W}
    (h : g.Sends p hW m m') (f : CSManifold.Hom N M) {W' : Opens N.space}
    (h' : W' ≤ Opens.comap f.toContinuousMap W) :
    g.Sends (p.comp f) (fun _ hx => hW (h' hx)) ((m.pullback f).restrict h')
      ((m'.pullback f).restrict h') :=
  sends_iff.2 ((congrArg (fun m : PlanePoint M W => (m.pullback f).restrict h')
    (sends_iff.1 h)).trans ((along_act f h' _ _).symm.trans
      (congrArg (PlaneIsometry.act · _) (along_along f p hW h' g))))

end PlaneIsometry

namespace PlaneChart

variable {p : CSManifold.Hom M S} {c c' c'' : PlaneChart M} {y : M.space}

theorem IsometricAt.symm (h : IsometricAt p c c' y) : IsometricAt p c' c y := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  refine ⟨V, g⁻¹, W, hc', hc, hV, hy, PlaneIsometry.sends_iff.2 ?_⟩
  rw [PlaneIsometry.sends_iff.1 e, PlaneIsometry.along_inv, ← PlaneIsometry.mul_act, inv_mul_cancel,
    PlaneIsometry.one_act]

theorem IsometricAt.trans (h : IsometricAt p c c' y) (h' : IsometricAt p c' c'' y) :
    IsometricAt p c c'' y := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  obtain ⟨V', g', W', hd, hd', hV', hy', e'⟩ := h'
  have hW : W ⊓ W' ≤ Opens.comap p.toContinuousMap (V ⊓ V') := fun x hx => ⟨hV hx.1, hV' hx.2⟩
  refine ⟨V ⊓ V', g'.restrict inf_le_right * g.restrict inf_le_left, W ⊓ W',
    inf_le_left.trans hc, inf_le_right.trans hd', hW, ⟨hy, hy'⟩, PlaneIsometry.sends_iff.2 ?_⟩
  have h₁ := congrArg (PlanePoint.restrict · (inf_le_left : W ⊓ W' ≤ W))
    (PlaneIsometry.sends_iff.1 e)
  have h₂ := congrArg (PlanePoint.restrict · (inf_le_right : W ⊓ W' ≤ W'))
    (PlaneIsometry.sends_iff.1 e')
  simp only [PlaneIsometry.act_restrict, PlanePoint.restrict_restrict,
    PlaneIsometry.restrict_along] at h₁ h₂
  rw [PlaneIsometry.along_mul, PlaneIsometry.mul_act, PlaneIsometry.along_restrict,
    PlaneIsometry.along_restrict, ← h₁]
  exact h₂

/-- Charts that are isometric remain so after pullback along a morphism. -/
theorem IsometricAt.pullback {p' : CSManifold.Hom N S'} {f : CSManifold.Hom S' S}
    {φ : CSManifold.Hom N M} (hφ : p.comp φ = f.comp p') {y : N.space}
    (h : IsometricAt p c c' (φ y)) : IsometricAt p' (c.pullback φ) (c'.pullback φ) y := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  have hp : Opens.comap φ.toContinuousMap W ≤ Opens.comap (f.comp p').toContinuousMap V := by
    rw [← hφ]
    exact fun x hx => hV hx
  have key : ∀ (k : CSManifold.Hom N S) (hk : Opens.comap φ.toContinuousMap W ≤
      Opens.comap k.toContinuousMap V), k = p.comp φ →
      g.along k hk = (g.along p hV).along φ le_rfl := by
    rintro _ hk rfl
    exact (PlaneIsometry.along_along φ p hV le_rfl g).symm
  have e' := congrArg (fun m => (PlanePoint.pullback m φ).restrict le_rfl)
    (PlaneIsometry.sends_iff.1 e)
  have hr : ∀ (d : PlaneChart M) (hd : W ≤ d.domain), (d.pullback φ).coords.restrict
      (fun _ hx => hd hx) = ((d.coords.restrict hd).pullback φ).restrict le_rfl :=
    fun d hd => (PlanePoint.restrict_pullback hd le_rfl _).symm
  refine ⟨Opens.comap f.toContinuousMap V, g.along f le_rfl, Opens.comap φ.toContinuousMap W,
    fun x hx => hc hx, fun x hx => hc' hx, hp, hy, PlaneIsometry.sends_iff.2 ?_⟩
  refine (hr c' hc').trans (e'.trans ?_)
  refine (PlaneIsometry.along_act φ le_rfl _ _).symm.trans ?_
  rw [← key _ hp hφ.symm, ← hr c hc]
  exact congrArg (PlaneIsometry.act · _) (PlaneIsometry.along_along p' f le_rfl hp g).symm

end PlaneChart

/-- The composite of two isometries of families. -/
def EuclideanFamily.Isometry.comp {S'' : CSManifold.{u}} {f : CSManifold.Hom S' S}
    {f' : CSManifold.Hom S'' S'} {Y'' : EuclideanFamily S''} {Y' : EuclideanFamily S'}
    {Y : EuclideanFamily S} (g : EuclideanFamily.Isometry f Y' Y)
    (h : EuclideanFamily.Isometry f' Y'' Y') : EuclideanFamily.Isometry (f.comp f') Y'' Y where
  map := g.map.comp h.map
  proj_comp := (congrArg (CSManifold.Hom.comp · h.map) g.proj_comp).trans
    (congrArg f.comp h.proj_comp)
  isometricAt c'' hc'' c hc y hy hy' := by
    obtain ⟨c', hc', hd⟩ := Y'.exists_chart (h.map y)
    exact (h.isometricAt c'' hc'' c' hc' y hy hd).trans
      ((g.isometricAt c' hc' c hc _ hd hy').pullback h.proj_comp)

end FurtherTheory

end
