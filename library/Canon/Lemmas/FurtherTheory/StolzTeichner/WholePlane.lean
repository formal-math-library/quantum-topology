import Canon.Lemmas.FurtherTheory.StolzTeichner.Translation

/-!
# The super Euclidean plane over a superdomain

Morphisms into the product of a superdomain with the whole super Euclidean plane are pairs of a
morphism to the superdomain and a point of the plane.  Translations and the element `-1` of
`Spin(2)` give isometries of these products.

## Main definitions

* `FurtherTheory.CSManifold.wholePlane q V`: the product of the superdomain `V^{p|q}` with the
  plane.
* `FurtherTheory.CSManifold.toWhole f m`: the morphism to it given by `f` and the point `m`.
* `FurtherTheory.CSManifold.wholeFamily`: the product as a family of surfaces, with charts on small
  open sets.
* `FurtherTheory.CSManifold.planeMap f a ε`: the isometry over `f` given by a point `a` and a sign
  `ε`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

theorem ComplexSuperalgebra.mul_mul_mul_self_of_odd (A : ComplexSuperalgebra.{u}) {a b : A}
    (ha : A.parity a = -a) (hb : A.parity b = -b) : a * b * (a * b) = 0 := by
  have h : A.parity (a * b) = a * b := by rw [map_mul, ha, hb, neg_mul_neg]
  rw [mul_assoc, ← A.even_comm _ _ h, mul_assoc, A.mul_self_of_odd hb, mul_zero, mul_zero]

namespace CSManifold

theorem Hom.restrict_pullback_global {M N : CSManifold.{u}} (f : Hom M N) {U : Opens N.space}
    {W : Opens M.space} (h : W ≤ Opens.comap f.toContinuousMap U) (a : N.functions ⊤) :
    M.restrict h (f.pullback U (N.restrict le_top a)) = M.restrict le_top (f.onGlobal a) :=
  (congrArg _ (f.pullback_restrict le_top a)).trans
    ((M.restrict_restrict _ _ _).trans (M.restrict_restrict _ _ _).symm)

end CSManifold

namespace PlanePoint

variable {M N : CSManifold.{u}}

/-- The composite of a point of the plane over a supermanifold with a morphism. -/
def comp (m : PlanePoint N ⊤) (f : Hom M N) : PlanePoint M ⊤ :=
  (m.pullback f).restrict (top_le_comap fun _ => trivial)

theorem restrict_restrict {U V W : Opens M.space} (m : PlanePoint M W) (h : V ≤ W) (h' : U ≤ V) :
    (m.restrict h).restrict h' = m.restrict (h'.trans h) :=
  PlanePoint.ext (M.restrict_restrict _ _ _) (M.restrict_restrict _ _ _) (M.restrict_restrict _ _ _)

theorem restrict_pullback_restrict (m : PlanePoint N ⊤) {f : Hom M N} {U : Opens N.space}
    {W : Opens M.space} (h : W ≤ Opens.comap f.toContinuousMap U) :
    ((m.restrict (le_top : U ≤ ⊤)).pullback f).restrict h = (m.comp f).restrict le_top :=
  PlanePoint.ext (f.restrict_pullback_global h _) (f.restrict_pullback_global h _)
    (f.restrict_pullback_global h _)

theorem pullback_restrict_eq_iff {m : PlanePoint N ⊤} {U : Opens N.space} {f : Hom M N}
    (hf : ∀ x, f x ∈ U) {m' : PlanePoint M ⊤} :
    (m.restrict (le_top : U ≤ ⊤)).pullback f = m'.restrict le_top ↔ m.comp f = m' := by
  have h : ∀ a : N.functions ⊤, f.onOpen U hf (N.restrict le_top a) = f.onGlobal a := fun a => by
    refine (congrArg _ (f.pullback_restrict le_top a)).trans ?_
    exact M.restrict_restrict _ _ _
  rw [pullback_eq_restrict_iff _ _ hf, PlanePoint.ext_iff]
  exact and_congr (iff_of_eq (congrArg (· = m'.z) (h _)))
    (and_congr (iff_of_eq (congrArg (· = m'.zbar) (h _))) (iff_of_eq (congrArg (· = m'.θ) (h _))))

/-- The point `m` turned by the sign `ε` and translated by the point `a`. -/
def move (a : PlanePoint M ⊤) (ε : ℤˣ) (m : PlanePoint M ⊤) : PlanePoint M ⊤ where
  z := a.z + m.z
  zbar := a.zbar + m.zbar + a.θ * ((ε : ℤ) • m.θ)
  θ := a.θ + (ε : ℤ) • m.θ
  parity_z := by rw [map_add, a.parity_z, m.parity_z]
  parity_zbar := by
    rw [map_add, map_add, a.parity_zbar, m.parity_zbar, map_mul, map_zsmul, a.parity_θ, m.parity_θ,
      smul_neg, neg_mul_neg]
  parity_θ := by rw [map_add, map_zsmul, a.parity_θ, m.parity_θ, smul_neg, neg_add]
  conj x hx := by
    obtain ⟨c, hc, hc'⟩ := a.conj x hx
    obtain ⟨d, hd, hd'⟩ := m.conj x hx
    refine ⟨c + d, hc.add hx hd, ?_⟩
    have h := (hc'.add hx hd').add hx
      (hasValue_mul_of_odd hx a.parity_θ ((ε : ℤ) • m.θ))
    rwa [add_zero, ← map_add] at h

/-- The point of the plane given by an odd function. -/
def odd (η : M.functions ⊤) (h : (M.functions ⊤).parity η = -η) : PlanePoint M ⊤ where
  z := 0
  zbar := 0
  θ := η
  parity_z := map_zero _
  parity_zbar := map_zero _
  parity_θ := h
  conj x hx := by
    have := M.hasValue_algebraMap hx 0
    rw [map_zero] at this
    exact ⟨0, this, by rwa [map_zero]⟩

theorem comp_comp {L : CSManifold.{u}} (m : PlanePoint N ⊤) (f : Hom M N) (g : Hom L M) :
    (m.comp f).comp g = m.comp (f.comp g) :=
  PlanePoint.ext (Hom.onGlobal_comp _ _ _).symm (Hom.onGlobal_comp _ _ _).symm
    (Hom.onGlobal_comp _ _ _).symm

theorem move_comp (a : PlanePoint N ⊤) (ε : ℤˣ) (m : PlanePoint N ⊤) (f : Hom M N) :
    (a.move ε m).comp f = (a.comp f).move ε (m.comp f) :=
  PlanePoint.ext (map_add f.onGlobal.toAlgHom _ _)
    ((map_add f.onGlobal.toAlgHom _ _).trans (congrArg₂ (· + ·) (map_add f.onGlobal.toAlgHom _ _)
      ((map_mul f.onGlobal.toAlgHom _ _).trans (congrArg _ (map_zsmul f.onGlobal.toAlgHom _ _)))))
    ((map_add f.onGlobal.toAlgHom _ _).trans (congrArg _ (map_zsmul f.onGlobal.toAlgHom _ _)))

theorem move_move (a b m : PlanePoint M ⊤) (ε δ : ℤˣ) :
    a.move ε (b.move δ m) = (a.move ε b).move (ε * δ) m := by
  refine PlanePoint.ext (add_assoc _ _ _).symm ?_ ?_
  · change a.zbar + (b.zbar + m.zbar + b.θ * ((δ : ℤ) • m.θ)) +
        a.θ * ((ε : ℤ) • (b.θ + (δ : ℤ) • m.θ)) =
      a.zbar + b.zbar + a.θ * ((ε : ℤ) • b.θ) + m.zbar +
        (a.θ + (ε : ℤ) • b.θ) * (((ε * δ : ℤˣ) : ℤ) • m.θ)
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
      simp <;> noncomm_ring
  · change a.θ + (ε : ℤ) • (b.θ + (δ : ℤ) • m.θ) = a.θ + (ε : ℤ) • b.θ + ((ε * δ : ℤˣ) : ℤ) • m.θ
    rw [smul_add, smul_smul, Units.val_mul, add_assoc]

/-- The isometry given by a translation and a sign. -/
def isometry (a : PlanePoint M ⊤) (ε : ℤˣ) : PlaneIsometry M ⊤ where
  shift := a
  spin := Units.map (Int.castRingHom (M.functions ⊤) : ℤ →* M.functions ⊤) ε
  parity_spin := map_intCast (M.functions ⊤).parity ε
  norm_spin x hx := ⟨(ε : ℤ), by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp, by
    have := M.hasValue_algebraMap hx (ε : ℤ)
    rwa [map_intCast] at this⟩

theorem restrict_sign (ε : ℤˣ) (p : Hom M N) {W : Opens M.space}
    (hW : W ≤ Opens.comap p.toContinuousMap ⊤) : M.restrict hW (p.pullback ⊤ (Units.map
      (Int.castRingHom (N.functions ⊤) : ℤ →* N.functions ⊤) ε)) = ((ε : ℤ) : M.functions W) :=
  (congrArg _ (map_intCast _ _)).trans (map_intCast _ _)

theorem restrict_spin_isometry (a : PlanePoint N ⊤) (ε : ℤˣ) (p : Hom M N) {W : Opens M.space}
    (hW : W ≤ Opens.comap p.toContinuousMap ⊤) :
    M.restrict hW (p.pullback ⊤ ↑(a.isometry ε).spin⁻¹) = ((ε : ℤ) : M.functions W) :=
  (restrict_sign ε⁻¹ p hW).trans (by rw [Int.units_inv_eq_self])

theorem sends_isometry (a : PlanePoint N ⊤) (ε : ℤˣ) (p : Hom M N) (m : PlanePoint M ⊤)
    {W : Opens M.space} (hW : W ≤ Opens.comap p.toContinuousMap ⊤) :
    (a.isometry ε).Sends p hW (m.restrict le_top) (((a.comp p).move ε m).restrict le_top) := by
  have hr : ∀ b, M.restrict (le_top : W ≤ ⊤) (p.onGlobal b) = M.restrict hW (p.pullback ⊤ b) :=
    fun b => M.restrict_restrict _ _ _
  have h₂ : ∀ (ε : ℤˣ) (b : M.functions W), M.restrict hW (p.pullback ⊤ (Units.map
      (Int.castRingHom (N.functions ⊤) : ℤ →* N.functions ⊤) ε)) ^ 2 * b = b := fun ε b => by
    rw [restrict_sign, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one,
      Int.cast_one, one_mul]
  have h₁ : ∀ b : M.functions ⊤, M.restrict (le_top : W ≤ ⊤) ((ε : ℤ) • b) = M.restrict hW
      (p.pullback ⊤ ↑(a.isometry ε).spin⁻¹) * M.restrict le_top b := fun b => by
    rw [restrict_spin_isometry, map_zsmul, zsmul_eq_mul]
  refine PlanePoint.ext ?_ ?_ ?_
  · exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hr _) (h₂ ε _).symm)
  · refine (map_add _ _ _).trans (congrArg₂ (· + ·) ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (hr _) (h₂ ε⁻¹ _).symm)) ((map_mul _ _ _).trans ?_))
    exact congrArg₂ (· * ·) (hr _) (h₁ _)
  · exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hr _) (h₁ _))

end PlanePoint

namespace CSManifold

variable {p q : ℕ}

/-- The product of an open set of parameters with the complex plane. -/
def wholeOpens (V : Opens (EuclideanSpace ℝ (Fin p))) : Opens (EuclideanSpace ℝ (Fin p) × ℂ) :=
  ⟨{x | x.1 ∈ V}, V.2.preimage continuous_fst⟩

/-- The product of the superdomain `V^{p|q}` with the super Euclidean plane. -/
abbrev wholePlane (q : ℕ) (V : Opens (EuclideanSpace ℝ (Fin p))) : CSManifold.{0} :=
  planeDomain q (wholeOpens V)

/-- The projection to the parameters. -/
def wholeProj (q : ℕ) (V : Opens (EuclideanSpace ℝ (Fin p))) :
    Hom (wholePlane q V) (superDomain p q V) :=
  planeProj q fun _ h => h

/-- The coordinates `z`, `z̄` and `θ` of a plane domain. -/
def standardPoint (q : ℕ) (D : Opens (EuclideanSpace ℝ (Fin p) × ℂ)) :
    PlanePoint (planeDomain q D) ⊤ where
  z := zCoord q D
  zbar := zbarCoord q D
  θ := oddCoord (Fin.last q)
  parity_z := by
    rw [zCoord, map_add, ((planeDomain q D).functions ⊤).parity_smul, parity_evenCoord,
      parity_evenCoord]
  parity_zbar := by
    rw [zbarCoord, map_sub, ((planeDomain q D).functions ⊤).parity_smul, parity_evenCoord,
      parity_evenCoord]
  parity_θ := parity_oddCoord _
  conj x hx := ⟨(splitPlane p x.1).2,
    (hasValue_superDomain_iff hx).2 ((congrArg _ (zCoord_apply _)).trans (AlgHom.commutes _ _)),
    (hasValue_superDomain_iff hx).2 ((congrArg _ (zbarCoord_apply _)).trans (AlgHom.commutes _ _))⟩

variable {V : Opens (EuclideanSpace ℝ (Fin p))} {T : CSManifold.{0}}

theorem existsUnique_toWhole (f : Hom T (superDomain p q V)) (m : PlanePoint T ⊤) :
    ∃! g : Hom T (wholePlane q V), (wholeProj q V).comp g = f ∧ (standardPoint q _).comp g = m :=
  (existsUnique_congr fun _ => and_congr_right' PlanePoint.ext_iff.symm).1
    (existsUnique_toPlane (fun _ h => h) f m fun t =>
      (m.conj t trivial).imp fun _ hw => ⟨hw.1, (f t).2⟩)

/-- The morphism to the product of a superdomain with the plane that is given by a pair. -/
def toWhole (f : Hom T (superDomain p q V)) (m : PlanePoint T ⊤) : Hom T (wholePlane q V) :=
  (existsUnique_toWhole f m).choose

theorem toWhole_spec (f : Hom T (superDomain p q V)) (m : PlanePoint T ⊤) :
    (wholeProj q V).comp (toWhole f m) = f ∧ (standardPoint q _).comp (toWhole f m) = m :=
  (existsUnique_toWhole f m).choose_spec.1

theorem hom_ext_whole {g g' : Hom T (wholePlane q V)}
    (h : (wholeProj q V).comp g = (wholeProj q V).comp g')
    (h' : (standardPoint q _).comp g = (standardPoint q _).comp g') : g = g' :=
  (existsUnique_toWhole _ _).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

theorem hasValue_zCoord {D : Opens (EuclideanSpace ℝ (Fin p) × ℂ)} (x : joinOpens D) :
    (planeDomain q D).HasValue (zCoord q D) x (splitPlane p x.1).2 :=
  (hasValue_superDomain_iff (V := ⊤) trivial).2
    ((congrArg _ (zCoord_apply _)).trans (AlgHom.commutes _ _))

theorem splitPlane_toWhole {f : Hom T (superDomain p q V)} {m : PlanePoint T ⊤} {t : T.space}
    {w : ℂ} (h : T.HasValue m.z t w) : splitPlane p (toWhole f m t).1 = ((f t).1, w) := by
  obtain ⟨h₁, h₂⟩ := toWhole_spec f m
  refine Prod.ext (congrArg (fun g : Hom T (superDomain p q V) => (g t).1) h₁) ?_
  refine HasValue.unique (U := ⊤) trivial ?_ h
  rw [← congrArg PlanePoint.z h₂]
  exact ((hasValue_zCoord _).pullback (toWhole f m)).restrict _ trivial

/-- The coordinates `z`, `z̄` and `θ` on an open set. -/
def smallChart (U : Opens (wholePlane q V).space) : PlaneChart (wholePlane q V) :=
  ⟨U, (standardPoint q _).restrict le_top⟩

theorem isOpenEmbedding_smallChart (U : Opens (wholePlane q V).space) :
    (smallChart U).IsOpenEmbedding (wholeProj q V) := by
  let j : V × ℂ → joinOpens (wholeOpens V) := fun x =>
    ⟨(splitPlane p).symm (x.1.1, x.2), symm_mem_joinOpens x.1.2⟩
  have hj : ∀ (y : joinOpens (wholeOpens V)) s w, splitPlane p y.1 = (s.1, w) → j (s, w) = y :=
    fun y s w h => Subtype.ext ((splitPlane p).symm_apply_eq.2 h.symm)
  have hj' : Continuous j := by fun_prop
  refine ⟨j ⁻¹' (U : Set (wholePlane q V).space), U.2.preimage hj',
    fun y hy => ⟨_, (hasValue_zCoord y).restrict _ hy, ?_⟩, fun T f m hm => ?_⟩
  · exact (congrArg (· ∈ U) (hj y ⟨(splitPlane p y.1).1, y.2⟩ _ rfl)).mpr hy
  · have hU : ∀ t, toWhole f m t ∈ U := fun t => by
      obtain ⟨w, hw, h⟩ := hm t
      exact (congrArg (· ∈ U) (hj _ (f t) w (splitPlane_toWhole hw))).mp h
    refine ⟨toWhole f m, ⟨hU, (toWhole_spec f m).1,
      (PlanePoint.pullback_restrict_eq_iff hU).2 (toWhole_spec f m).2⟩, fun g ⟨h₁, h₂, h₃⟩ => ?_⟩
    exact hom_ext_whole (h₂.trans (toWhole_spec f m).1.symm)
      (((PlanePoint.pullback_restrict_eq_iff h₁).1 h₃).trans (toWhole_spec f m).2.symm)

variable {p' q' : ℕ} {V' : Opens (EuclideanSpace ℝ (Fin p'))}

/-- The map of planes over the morphism `f` of the parameters that turns by the sign `ε` and
translates by the point `a`. -/
def planeMap (f : Hom (superDomain p' q' V') (superDomain p q V))
    (a : PlanePoint (superDomain p' q' V') ⊤) (ε : ℤˣ) : Hom (wholePlane q' V') (wholePlane q V) :=
  toWhole (f.comp (wholeProj q' V')) ((a.comp (wholeProj q' V')).move ε (standardPoint q' _))

section

variable (f : Hom (superDomain p' q' V') (superDomain p q V))
  (a : PlanePoint (superDomain p' q' V') ⊤) (ε : ℤˣ)

theorem wholeProj_comp_planeMap :
    (wholeProj q V).comp (planeMap f a ε) = f.comp (wholeProj q' V') :=
  (toWhole_spec _ _).1

theorem standardPoint_comp_planeMap : (standardPoint q _).comp (planeMap f a ε) =
    (a.comp (wholeProj q' V')).move ε (standardPoint q' _) :=
  (toWhole_spec _ _).2

theorem sends_planeMap {U' : Opens (wholePlane q' V').space} {U : Opens (wholePlane q V).space}
    {W : Opens (wholePlane q' V').space} (h : W ≤ U')
    (h' : W ≤ Opens.comap (planeMap f a ε).toContinuousMap U)
    (hV : W ≤ Opens.comap (wholeProj q' V').toContinuousMap ⊤) :
    (a.isometry ε).Sends (wholeProj q' V') hV ((smallChart U').coords.restrict h)
      (((smallChart U).pullback (planeMap f a ε)).coords.restrict h') := by
  have e := ((standardPoint q _).restrict_pullback_restrict h').trans
    (congrArg (fun m : PlanePoint _ ⊤ => m.restrict (le_top : W ≤ ⊤))
      (standardPoint_comp_planeMap f a ε))
  have e' := (standardPoint q' (wholeOpens V')).restrict_restrict le_top h
  exact (iff_of_eq (congrArg₂ ((a.isometry ε).Sends _ _) e' e)).mpr
    (a.sends_isometry ε (wholeProj q' V') (standardPoint q' _) _)

theorem isometricAt_planeMap (U' : Opens (wholePlane q' V').space)
    (U : Opens (wholePlane q V).space) {y : (wholePlane q' V').space} (hy : y ∈ U')
    (hy' : planeMap f a ε y ∈ U) : PlaneChart.IsometricAt (wholeProj q' V') (smallChart U')
      ((smallChart U).pullback (planeMap f a ε)) y :=
  ⟨⊤, a.isometry ε, U' ⊓ Opens.comap (planeMap f a ε).toContinuousMap U, inf_le_left, inf_le_right,
    fun _ _ => trivial, ⟨hy, hy'⟩, sends_planeMap f a ε _ _ _⟩

/-- Such maps are composed like isometries of the plane. -/
theorem planeMap_comp {p₁ q₁ : ℕ} {V₁ : Opens (EuclideanSpace ℝ (Fin p₁))}
    (f' : Hom (superDomain p₁ q₁ V₁) (superDomain p' q' V'))
    (a' : PlanePoint (superDomain p₁ q₁ V₁) ⊤) (ε' : ℤˣ) :
    (planeMap f a ε).comp (planeMap f' a' ε') =
      planeMap (f.comp f') ((a.comp f').move ε a') (ε * ε') := by
  refine hom_ext_whole ?_ ?_
  · refine (congrArg (Hom.comp · _) (wholeProj_comp_planeMap f a ε)).trans ?_
    refine (congrArg f.comp (wholeProj_comp_planeMap f' a' ε')).trans ?_
    exact (wholeProj_comp_planeMap (f.comp f') _ _).symm
  · rw [standardPoint_comp_planeMap, ← PlanePoint.comp_comp, standardPoint_comp_planeMap,
      PlanePoint.move_comp, standardPoint_comp_planeMap, PlanePoint.comp_comp,
      wholeProj_comp_planeMap, ← PlanePoint.comp_comp, PlanePoint.move_move, PlanePoint.move_comp]

end

theorem planeMap_id : planeMap (.id (superDomain p q V)) (.odd 0 (by rw [map_zero, neg_zero])) 1 =
    .id (wholePlane q V) := by
  refine hom_ext_whole (wholeProj_comp_planeMap _ _ _)
    ((standardPoint_comp_planeMap _ _ _).trans ?_)
  have h : (wholeProj q V).onGlobal 0 = 0 := map_zero (wholeProj q V).onGlobal.toAlgHom
  have h' := (wholePlane q V).restrict_refl ⊤
  refine PlanePoint.ext ?_ ?_ ?_
  · exact (congrArg (· + _) h).trans ((zero_add _).trans (h' _).symm)
  · refine (congrArg₂ (· + ·) (congrArg (· + _) h) (congrArg (· * _) h)).trans ?_
    exact (congrArg₂ (· + ·) (zero_add _) (zero_mul _)).trans ((add_zero _).trans (h' _).symm)
  · exact (congrArg₂ (· + ·) h (one_zsmul _)).trans ((zero_add _).trans (h' _).symm)

/-- The product of a superdomain with the plane as a family of surfaces, with charts on the open
sets of a cover. -/
def wholeFamily (A : Set (Opens (wholePlane q V).space)) (hA : ∀ y, ∃ U ∈ A, y ∈ U) :
    EuclideanFamily (superDomain p q V) where
  total := wholePlane q V
  proj := wholeProj q V
  atlas := smallChart '' A
  isOpenEmbedding := forall_mem_image.2 fun U _ => isOpenEmbedding_smallChart U
  exists_chart y := let ⟨U, hU, hy⟩ := hA y; ⟨_, ⟨U, hU, rfl⟩, hy⟩
  isometricAt := by
    rintro _ ⟨U, -, rfl⟩ _ ⟨U', -, rfl⟩ y hy hy'
    have h := isometricAt_planeMap (.id (superDomain p q V)) (.odd 0 (by rw [map_zero, neg_zero])) 1
      U U' hy
    rw [planeMap_id] at h
    exact h hy'

/-- The map of planes given by a translation and a sign as an isometry. -/
def wholeIsometry (f : Hom (superDomain p' q' V') (superDomain p q V))
    (a : PlanePoint (superDomain p' q' V') ⊤) (ε : ℤˣ) {A' : Set (Opens (wholePlane q' V').space)}
    {hA' : ∀ y, ∃ U ∈ A', y ∈ U} {A : Set (Opens (wholePlane q V).space)}
    {hA : ∀ y, ∃ U ∈ A, y ∈ U} :
    EuclideanFamily.Isometry f (wholeFamily A' hA') (wholeFamily A hA) where
  map := planeMap f a ε
  proj_comp := wholeProj_comp_planeMap f a ε
  isometricAt := by
    rintro _ ⟨U', -, rfl⟩ _ ⟨U, -, rfl⟩ y hy hy'
    exact isometricAt_planeMap f a ε U' U hy hy'

end CSManifold

end FurtherTheory

end
