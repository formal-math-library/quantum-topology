import Canon.Lemmas.FurtherTheory.StolzTeichner.Subfamily

/-!
# Change of charts

The charts of a family of super Euclidean surfaces may be moved by isometries of the plane that
depend on the parameters.

## Main definitions

* `FurtherTheory.PlaneChart.moved`: the moved chart.
* `FurtherTheory.EuclideanFamily.withAtlas`: the family with another atlas of isometric charts.
-/

open TopologicalSpace Set

noncomputable section

namespace FurtherTheory

open CSManifold

variable {M S : CSManifold.{0}}

namespace PlaneIsometry

theorem act_eq_iff {U : Opens M.space} {g : PlaneIsometry M U} {m m' : PlanePoint M U} :
    g.act m = m' ↔ m = g⁻¹.act m' := by
  constructor
  · rintro rfl
    rw [← mul_act, inv_mul_cancel, one_act]
  · rintro rfl
    rw [← mul_act, mul_inv_cancel, one_act]

/-- The pullback of a global isometry of the plane to an open set. -/
def alongTop (g : PlaneIsometry S ⊤) (p : Hom M S) (W : Opens M.space) : PlaneIsometry M W :=
  g.along p (V := ⊤) fun _ _ => trivial

theorem alongTop_inv (g : PlaneIsometry S ⊤) (p : Hom M S) (W : Opens M.space) :
    g⁻¹.alongTop p W = (g.alongTop p W)⁻¹ :=
  along_inv p _ g

theorem alongTop_act_pullback {N : CSManifold.{0}} (g : PlaneIsometry S ⊤) (p : Hom M S)
    (f : Hom N M) {W : Opens M.space} (m : PlanePoint M W) : ((g.alongTop p W).act m).pullback f =
      (g.alongTop (p.comp f) (Opens.comap f.toContinuousMap W)).act (m.pullback f) := by
  have h := along_act f (le_rfl : Opens.comap f.toContinuousMap W ≤ _) (g.alongTop p W) m
  rw [PlanePoint.restrict_refl, PlanePoint.restrict_refl] at h
  exact h.symm.trans (congrArg (PlaneIsometry.act · _) (along_along f p _ le_rfl g))

theorem alongTop_act_restrict (g : PlaneIsometry S ⊤) (p : Hom M S) {W W' : Opens M.space}
    (h : W' ≤ W) (m : PlanePoint M W) :
    ((g.alongTop p W).act m).restrict h = (g.alongTop p W').act (m.restrict h) :=
  (act_restrict _ h m).trans (congrArg (PlaneIsometry.act · _) (restrict_along p _ h g))

end PlaneIsometry

namespace PlaneChart

/-- The chart whose coordinates are moved by an isometry of the plane over the parameters. -/
def moved (p : Hom M S) (c : PlaneChart M) (g : PlaneIsometry S ⊤) : PlaneChart M :=
  ⟨c.domain, (g.alongTop p c.domain).act c.coords⟩

variable {p : Hom M S} {c : PlaneChart M}

theorem isometricAt_moved (p : Hom M S) (g : PlaneIsometry S ⊤) {y : M.space} (hy : y ∈ c.domain) :
    IsometricAt p c (c.moved p g) y :=
  ⟨⊤, g, c.domain, le_rfl, le_rfl, fun _ _ => trivial, hy,
    PlaneIsometry.sends_iff.2 (g.alongTop_act_restrict p le_rfl c.coords)⟩

theorem IsOpenEmbedding.moved (h : c.IsOpenEmbedding p) (g : PlaneIsometry S ⊤) :
    (c.moved p g).IsOpenEmbedding p := by
  obtain ⟨O, hO, h₁, h₂⟩ := h
  choose a ha using fun s : (⊤ : Opens S.space) => exists_hasValue s.2 g⁻¹.shift.z
  choose v hv using fun s : (⊤ : Opens S.space) =>
    exists_hasValue s.2 (g⁻¹.spin : S.functions ⊤)
  have hm : ∀ {T : CSManifold.{0}} (f : Hom T S) {W : Opens T.space} {m : PlanePoint T W}
      {x : T.space} (hx : x ∈ W) {w : ℂ}, T.HasValue m.z x w →
        T.HasValue ((g⁻¹.alongTop f W).act m).z x
          (a ⟨f x, trivial⟩ + v ⟨f x, trivial⟩ ^ 2 * w) := fun f W m x hx w hw =>
    (PlaneIsometry.sends_iff.2 rfl : g⁻¹.Sends f (fun _ _ => trivial) m _).hasValue hx (ha _) (hv _)
      hw
  refine ⟨(fun x : S.space × ℂ => (x.1, a ⟨x.1, trivial⟩ + v ⟨x.1, trivial⟩ ^ 2 * x.2)) ⁻¹' O,
    hO.preimage ?_, fun y hy => ?_, fun T f m hm' => ?_⟩
  · have hi : Continuous fun x : S.space × ℂ => (⟨x.1, trivial⟩ : (⊤ : Opens S.space)) :=
      continuous_fst.subtype_mk _
    exact continuous_fst.prodMk (((continuous_value ha).comp hi).add
      ((((continuous_value hv).comp hi).pow 2).mul continuous_snd))
  · obtain ⟨w, hw⟩ := exists_hasValue hy (c.moved p g).coords.z
    obtain ⟨w', hw', hwO⟩ := h₁ y hy
    have e : (g⁻¹.alongTop p c.domain).act (c.moved p g).coords = c.coords :=
      (congrArg (PlaneIsometry.act · _) (g.alongTop_inv p _)).trans
        (PlaneIsometry.act_eq_iff.1 rfl).symm
    obtain rfl := hw'.unique hy (e ▸ hm p hy hw)
    exact ⟨w, hw, hwO⟩
  · refine (existsUnique_congr fun k => and_congr_right fun _ => and_congr_right fun hk => ?_).1
      (h₂ T f ((g⁻¹.alongTop f ⊤).act m) fun t => ?_)
    · subst hk
      rw [PlaneIsometry.alongTop_act_restrict, PlaneIsometry.alongTop_inv,
        ← PlaneIsometry.act_eq_iff, ← PlaneIsometry.alongTop_act_pullback]
      rfl
    · obtain ⟨w, hw, hwO⟩ := hm' t
      exact ⟨_, hm f (W := ⊤) trivial hw, hwO⟩

/-- A translation adds the difference `z - z̄` of the point to that of the chart. -/
theorem moved_sub (p : Hom M S) (C : PlaneChart M) {a : PlanePoint S ⊤} (ha : a.θ = 0) :
    (C.moved p a.translation).coords.z - (C.moved p a.translation).coords.zbar =
      M.restrict le_top (p.onGlobal (a.z - a.zbar)) + (C.coords.z - C.coords.zbar) := by
  let r : S.functions ⊤ →ₐ[ℂ] M.functions C.domain :=
    ((M.restrict (V := Opens.comap p.toContinuousMap ⊤) fun _ _ => trivial).comp
      (p.pullback ⊤)).toAlgHom
  have h1 : r 1 = 1 := map_one r
  have h0 : r a.θ = 0 := ha ▸ map_zero r
  have hr : ∀ b, M.restrict le_top (p.onGlobal b) = r b := fun b => M.restrict_restrict _ _ _
  have key : ∀ x y u v w : M.functions C.domain, x + 1 ^ 2 * u - (y + 1 ^ 2 * v + 0 * (1 * w)) =
      x - y + (u - v) := fun x y u v w => by noncomm_ring
  rw [hr, map_sub]
  refine Eq.trans ?_ (key (r a.z) (r a.zbar) C.coords.z C.coords.zbar C.coords.θ)
  rw [← h1, ← h0]
  rfl

end PlaneChart

/-- The surfaces of a family with another atlas of isometric charts. -/
def EuclideanFamily.withAtlas (Y : EuclideanFamily S) (A : Set (PlaneChart Y.total))
    (h₁ : ∀ c ∈ A, c.IsOpenEmbedding Y.proj) (h₂ : ∀ y, ∃ c ∈ A, y ∈ c.domain)
    (h₃ : ∀ C ∈ Y.atlas, ∀ c ∈ A, ∀ y ∈ C.domain, y ∈ c.domain →
      PlaneChart.IsometricAt Y.proj C c y) : EuclideanFamily S where
  total := Y.total
  proj := Y.proj
  atlas := A
  isOpenEmbedding := h₁
  exists_chart := h₂
  isometricAt c hc c' hc' y hy hy' :=
    let ⟨C, hC, hCy⟩ := Y.exists_chart y
    (h₃ C hC c hc y hCy hy).symm.trans (h₃ C hC c' hc' y hCy hy')

/-- The identity as an isometry to the family with the old atlas. -/
def EuclideanFamily.ofWithAtlas (Y : EuclideanFamily S) (A : Set (PlaneChart Y.total))
    (h₁ : ∀ c ∈ A, c.IsOpenEmbedding Y.proj) (h₂ : ∀ y, ∃ c ∈ A, y ∈ c.domain)
    (h₃ : ∀ C ∈ Y.atlas, ∀ c ∈ A, ∀ y ∈ C.domain, y ∈ c.domain →
      PlaneChart.IsometricAt Y.proj C c y) : Isometry (.id S) (Y.withAtlas A h₁ h₂ h₃) Y where
  map := .id Y.total
  proj_comp := rfl
  isometricAt c hc C hC y hy hy' := (h₃ C hC c hc y hy' hy).symm

end FurtherTheory

end
