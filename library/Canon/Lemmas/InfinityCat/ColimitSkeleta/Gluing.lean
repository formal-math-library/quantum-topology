import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Shapes
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Initial vertices in fibre products of left fibrations

Over a quasicategory `C` with pushouts, a fibre product of left fibrations that have strongly
initial vertices has one as soon as one of the two maps is a left fibration.  For slices under
diagrams this says that the colimit of a union of two shapes is the pushout of their colimits
(Lurie, *Higher topos theory*, Proposition 4.2.3.10).

## Main results

* `SSet.trivialFibrations_pullbackMap`: a fibre product of trivial fibrations.
* `InfinityCat.exists_isStronglyInitial_iff_of_trivialFibration`: invariance.
* `InfinityCat.gluing.trivialFibrations_pairVertex`,
  `InfinityCat.gluing.trivialFibrations_pairCylinder`: the two comparisons.
* `InfinityCat.exists_isStronglyInitial_of_isPullback`: the theorem.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty

namespace SSet

/-- A map of cospans by trivial fibrations induces a trivial fibration of fibre products, if one
of the legs is a relative left fibration. -/
theorem trivialFibrations_pullbackMap {P X₁ X₀ X₂ Q Y₁ Y₀ Y₂ : SSet.{u}} {a₁ : P ⟶ X₁}
    {a₂ : P ⟶ X₂} {x₁ : X₁ ⟶ X₀} {x₂ : X₂ ⟶ X₀} {b₁ : Q ⟶ Y₁} {b₂ : Q ⟶ Y₂} {y₁ : Y₁ ⟶ Y₀}
    {y₂ : Y₂ ⟶ Y₀} (hP : IsPullback a₁ a₂ x₁ x₂) (hQ : IsPullback b₁ b₂ y₁ y₂) {φ₁ : X₁ ⟶ Y₁}
    {φ₀ : X₀ ⟶ Y₀} {φ₂ : X₂ ⟶ Y₂} (w₁ : x₁ ≫ φ₀ = φ₁ ≫ y₁) (w₂ : x₂ ≫ φ₀ = φ₂ ≫ y₂)
    (h₁ : trivialFibrations φ₁) (h₀ : trivialFibrations φ₀) (h₂ : trivialFibrations φ₂)
    (hrel : leftFibrations (pullback.lift x₂ φ₂ w₂ : X₂ ⟶ pullback φ₀ y₂)) :
    trivialFibrations (hQ.lift (a₁ ≫ φ₁) (a₂ ≫ φ₂)
      (by rw [Category.assoc, Category.assoc, ← w₁, ← w₂, hP.w_assoc])) := by
  have hq : trivialFibrations (pullback.lift x₂ φ₂ w₂ : X₂ ⟶ pullback φ₀ y₂) :=
    trivialFibrations_of_comp hrel
      (MorphismProperty.of_isPullback (P := (monomorphisms SSet.{u}).rlp) (IsPullback.of_hasPullback φ₀ y₂)
        h₀)
      (by rw [pullback.lift_snd]; exact h₂)
  intro A B j hj
  refine ⟨fun {s w} sq => ?_⟩
  have := h₁ j hj
  have hs₁ := congrArg (· ≫ b₁) sq.w
  simp only [Category.assoc, IsPullback.lift_fst] at hs₁
  have hs₂ := congrArg (· ≫ b₂) sq.w
  simp only [Category.assoc, IsPullback.lift_snd] at hs₂
  have sq₁ : CommSq (s ≫ a₁) j φ₁ (w ≫ b₁) := ⟨by rw [Category.assoc, hs₁]⟩
  have := hq j hj
  have hc : (sq₁.lift ≫ x₁) ≫ φ₀ = (w ≫ b₂) ≫ y₂ := by
    rw [Category.assoc, w₁, reassoc_of% sq₁.fac_right, hQ.w, Category.assoc]
  have sq₂ : CommSq (s ≫ a₂) j (pullback.lift x₂ φ₂ w₂ : X₂ ⟶ pullback φ₀ y₂)
      (pullback.lift (sq₁.lift ≫ x₁) (w ≫ b₂) hc) := ⟨by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [reassoc_of% sq₁.fac_left, hP.w]
    · simp only [Category.assoc, pullback.lift_snd]
      exact hs₂⟩
  have e₁ := congrArg (· ≫ pullback.fst _ _) sq₂.fac_right
  simp only [Category.assoc, pullback.lift_fst] at e₁
  have e₂ := congrArg (· ≫ pullback.snd _ _) sq₂.fac_right
  simp only [Category.assoc, pullback.lift_snd] at e₂
  refine ⟨⟨⟨hP.lift sq₁.lift sq₂.lift e₁.symm, hP.hom_ext ?_ ?_, hQ.hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, IsPullback.lift_fst, sq₁.fac_left]
  · rw [Category.assoc, IsPullback.lift_snd, sq₂.fac_left]
  · rw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst_assoc, sq₁.fac_right]
  · rw [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd_assoc, e₂]

end SSet

namespace InfinityCat

variable {C : SSet.{u}}

/-- Along a trivial fibration, strongly initial vertices exist on one side exactly when they
exist on the other. -/
theorem exists_isStronglyInitial_iff_of_trivialFibration {X Y : SSet.{u}} {φ : X ⟶ Y}
    (hφ : trivialFibrations φ) :
    (∃ x : X _⦋0⦌, IsStronglyInitial x) ↔ ∃ y : Y _⦋0⦌, IsStronglyInitial y := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨φ.app _ x, (isStronglyInitial_app_iff_of_trivialFibration hφ x).2 hx⟩
  · rintro ⟨y, hy⟩
    have := hφ (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι (monomorphisms.infer_property _)
    have hbot : ∀ {d : SimplexCategoryᵒᵖ},
        IsEmpty (((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj d) :=
      fun {d} => ⟨fun b => by simpa [boundary_zero] using b.2⟩
    obtain ⟨e⟩ : Nonempty (((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X) :=
      ⟨{ app := fun d => ↾fun b => (hbot (d := d)).elim b
         naturality := fun d d' f => by ext b; exact (hbot (d := d)).elim b }⟩
    have sq : CommSq e (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι φ (const y) := ⟨by
      ext⟩
    refine ⟨SSet.yonedaEquiv sq.lift, (isStronglyInitial_app_iff_of_trivialFibration hφ _).1 ?_⟩
    rwa [← SSet.yonedaEquiv_comp, sq.fac_right, yonedaEquiv_const]

namespace altSlice

variable {K T S : SSet.{u}}

/-- Postcompositions compose. -/
@[reassoc]
theorem postcomp_postcomp (F : T ⟶ S) (G : S ⟶ C) {p : K ⟶ T} {p' : K ⟶ S} {p'' : K ⟶ C}
    (hp : p ≫ F = p') (hp' : p' ≫ G = p'') :
    postcomp F hp ≫ postcomp G hp' =
      postcomp (F ≫ G) (by rw [reassoc_of% hp, hp']) := by
  ext n s
  exact altSlice.obj_ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Restriction commutes with postcomposition. -/
@[reassoc]
theorem restrictTo_postcomp {L : SSet.{u}} (F : T ⟶ S) (i : L ⟶ K) {p : K ⟶ T} {q : L ⟶ T}
    (h : i ≫ p = q) {p' : K ⟶ S} (hp : p ≫ F = p') {q' : L ⟶ S} (hq : q ≫ F = q') :
    restrictTo i h ≫ postcomp F hq = postcomp F hp ≫ restrictTo i (by rw [← hp, reassoc_of% h, hq]) := by
  subst h hp hq
  simp only [restrictTo, eqToHom_refl, Category.comp_id]
  ext n s
  exact altSlice.obj_ext (Category.assoc _ _ _) rfl

/-- Postcomposition with a left fibration, relative to the vertices, for a given image. -/
theorem leftFibrations_postcomp_apex_to {π : T ⟶ S} (hπ : leftFibrations π) {p : K ⟶ T}
    {p' : K ⟶ S} (hp : p ≫ π = p') :
    leftFibrations (pullback.lift (postcomp π hp) (forget p) (postcomp_forget π hp) :
      altSlice p ⟶ pullback (forget p') π) := by
  subst hp
  exact leftFibrations_postcomp_apex hπ p

/-- Postcomposition with a left fibration, relative to a restriction, for given images. -/
theorem leftFibrations_postcomp_restrictTo {L : SSet.{u}} {π : T ⟶ S} (hπ : leftFibrations π)
    (i : L ⟶ K) [Mono i] {p : K ⟶ T} {q : L ⟶ T} (h : i ≫ p = q) {p' : K ⟶ S} (hp : p ≫ π = p')
    {q' : L ⟶ S} (hq : q ≫ π = q') :
    leftFibrations (pullback.lift (restrictTo i h) (postcomp π hp)
      (restrictTo_postcomp π i h hp hq) : altSlice p ⟶
        pullback (postcomp π hq) (restrictTo i (by rw [← hp, reassoc_of% h, hq]))) := by
  subst h hp hq
  simp only [restrictTo, eqToHom_refl, Category.comp_id]
  exact leftFibrations_postcomp_restrict hπ i p

/-- Postcomposition with a left fibration is a left fibration of slices. -/
theorem leftFibrations_postcomp {π : T ⟶ S} (hπ : leftFibrations π) {p : K ⟶ T} {p' : K ⟶ S}
    (hp : p ≫ π = p') : leftFibrations (postcomp π hp) := by
  have h : leftFibrations (pullback.fst (forget p') π) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (IsPullback.of_hasPullback (forget p') π).flip hπ
  have := MorphismProperty.comp_mem (W := leftHornInclusions.{u}.rlp) _ _
    (leftFibrations_postcomp_apex_to hπ hp) h
  rwa [pullback.lift_fst] at this

end altSlice

open altSlice

/-- The vertex `0` of the interval, as a map. -/
noncomputable abbrev intervalZero : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  const (stdSimplex.obj₀Equiv.symm 0)

/-- The vertex `1` of the interval, as a map. -/
noncomputable abbrev intervalOne : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  const (stdSimplex.obj₀Equiv.symm 1)

instance mono_intervalZero : Mono intervalZero.{u} :=
  SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

instance mono_intervalOne : Mono intervalOne.{u} :=
  SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- Restriction from an edge to its target is a trivial fibration. -/
theorem trivialFibrations_restrictTo_intervalOne [Quasicategory C] {p : Δ[1] ⟶ C}
    {q : Δ[0] ⟶ C} (h : intervalOne ≫ p = q) : trivialFibrations (restrictTo intervalOne h) := by
  subst h
  simp only [restrictTo, eqToHom_refl, Category.comp_id]
  exact trivialFibrations_restrict_of_isOrth intervalOne p fun z =>
    sliceOver.isOrth_lastVertex (LiftsHomotopiesFromOne.altSliceOver_forget z) 1 p

/-- A strongly initial vertex has an edge to every vertex. -/
theorem exists_edge_of_isStronglyInitial {T : SSet.{u}} [Quasicategory T] {x : T _⦋0⦌}
    (hx : IsStronglyInitial x) (y : Δ[0] ⟶ T) :
    ∃ f : Δ[1] ⟶ T, intervalZero ≫ f = const x ∧ intervalOne ≫ f = y := by
  obtain ⟨σ, σ₀, σ₁⟩ := exists_boundary_one x (SSet.yonedaEquiv y)
  obtain ⟨τ, hτ⟩ := hx 0 σ σ₀
  refine ⟨τ, ?_, ?_⟩
  · rw [const_comp, ← σ₀, ← hτ]
    rfl
  · rw [const_comp, ← Equiv.apply_eq_iff_eq SSet.yonedaEquiv, yonedaEquiv_const, ← σ₁, ← hτ]
    rfl

section Leg

variable {T S : SSet.{u}} {π : T ⟶ S}

/-- For a vertex `d` of the source of a left fibration and an edge `g` from `b` to its image, the
slices under `d` and `g` map to the slice under `b` and the source by a left fibration. -/
theorem leftFibrations_leg_apex [Quasicategory S] (hπ : leftFibrations π) {d : T _⦋0⦌} {b : S _⦋0⦌}
    {g : Δ[1] ⟶ S} (hg₀ : intervalZero ≫ g = const b) (hg₁ : intervalOne ≫ g = const d ≫ π)
    (w : (pullback.snd (postcomp π (rfl : (const d : Δ[0] ⟶ T) ≫ π = _))
        (restrictTo intervalOne hg₁) ≫ restrictTo intervalZero hg₀) ≫ forget (const b) =
      (pullback.fst _ _ ≫ forget (const d)) ≫ π) :
    leftFibrations (pullback.lift (pullback.snd _ _ ≫ restrictTo intervalZero hg₀)
      (pullback.fst _ _ ≫ forget (const d)) w :
        pullback (postcomp π (rfl : (const d : Δ[0] ⟶ T) ≫ π = _))
          (restrictTo intervalOne hg₁) ⟶ pullback (forget (const b)) π) := by
  intro A Z j hj
  refine ⟨fun {s w} sq => ?_⟩
  have hs₁ := congrArg (· ≫ pullback.fst _ _) sq.w
  simp only [Category.assoc, pullback.lift_fst] at hs₁
  have hs₂ := congrArg (· ≫ pullback.snd _ _) sq.w
  simp only [Category.assoc, pullback.lift_snd] at hs₂
  have := leftFibrations_restrictTo intervalZero hg₀ j hj
  have sqy : CommSq (s ≫ pullback.snd _ _) j (restrictTo intervalZero hg₀)
      (w ≫ pullback.fst _ _) := ⟨by rw [Category.assoc, hs₁]⟩
  have hc : (sqy.lift ≫ restrictTo intervalOne hg₁) ≫ forget _ =
      (w ≫ pullback.snd _ _) ≫ π := by
    rw [Category.assoc, restrictTo_forget, Category.assoc, ← pullback.condition, ← Category.assoc w]
    conv_lhs => rw [← restrictTo_forget intervalZero hg₀, ← Category.assoc]
    exact congrArg (· ≫ forget _) sqy.fac_right
  have := leftFibrations_postcomp_apex_to hπ (rfl : (const d : Δ[0] ⟶ T) ≫ π = _) j hj
  have sqz : CommSq (s ≫ pullback.fst _ _) j
      (pullback.lift (postcomp π (rfl : (const d : Δ[0] ⟶ T) ≫ π = _)) (forget (const d)) (postcomp_forget π rfl))
      (pullback.lift (sqy.lift ≫ restrictTo intervalOne hg₁) (w ≫ pullback.snd _ _) hc) := ⟨by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [reassoc_of% sqy.fac_left, pullback.condition]
    · simp only [Category.assoc, pullback.lift_snd]
      exact hs₂⟩
  have z₁ := congrArg (· ≫ pullback.fst _ _) sqz.fac_right
  simp only [Category.assoc, pullback.lift_fst] at z₁
  have z₂ := congrArg (· ≫ pullback.snd _ _) sqz.fac_right
  simp only [Category.assoc, pullback.lift_snd] at z₂
  refine ⟨⟨⟨pullback.lift sqz.lift sqy.lift z₁, pullback.hom_ext ?_ ?_,
    pullback.hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, pullback.lift_fst, sqz.fac_left]
  · rw [Category.assoc, pullback.lift_snd, sqy.fac_left]
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc]
    exact sqy.fac_right
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc]
    exact z₂

/-- For an edge into the image of a vertex, the slice over the edge relative to the vertex is the
slice under the image of the edge, up to a trivial fibration. -/
theorem trivialFibrations_leg [Quasicategory S] {B : SSet.{u}} [Quasicategory B] {πS : S ⟶ B}
    (hS : leftFibrations πS) (hπ : leftFibrations (π ≫ πS)) (t : T _⦋0⦌) (h : Δ[1] ⟶ S)
    (hh : intervalOne ≫ h = const t ≫ π) :
    trivialFibrations (pullback.snd (postcomp π (rfl : (const t : Δ[0] ⟶ T) ≫ π = _))
      (restrictTo intervalOne hh) ≫ postcomp πS (rfl : h ≫ πS = _)) := by
  intro A Z j hj
  refine ⟨fun {s w} sq => ?_⟩
  have hh' : intervalOne ≫ h ≫ πS = (const t ≫ π) ≫ πS := by rw [reassoc_of% hh, Category.assoc]
  have := trivialFibrations_postcomp_vertex hπ t
    (Category.assoc (const t : Δ[0] ⟶ T) π πS).symm j hj
  have sqz : CommSq (s ≫ pullback.fst _ _) j (postcomp (π ≫ πS) (Category.assoc _ _ _).symm)
      (w ≫ restrictTo intervalOne hh') := ⟨by
    rw [← sq.w_assoc]
    simp only [Category.assoc]
    rw [← postcomp_postcomp π πS rfl rfl, pullback.condition_assoc,
      restrictTo_postcomp πS intervalOne hh (rfl : h ≫ πS = _) rfl]⟩
  have := trivialFibrations_of_comp
    (leftFibrations_postcomp_restrictTo hS intervalOne hh (rfl : h ≫ πS = _)
      (rfl : (const t ≫ π) ≫ πS = _))
    (MorphismProperty.of_isPullback (P := (monomorphisms SSet.{u}).rlp)
      (IsPullback.of_hasPullback (postcomp πS (rfl : (const t ≫ π) ≫ πS = _))
        (restrictTo intervalOne hh')).flip (trivialFibrations_restrictTo_intervalOne hh'))
    (by rw [pullback.lift_fst]; exact trivialFibrations_restrictTo_intervalOne hh) j hj
  have hy : (sqz.lift ≫ postcomp π rfl) ≫ postcomp πS rfl = w ≫ restrictTo intervalOne hh' :=
    (Category.assoc _ _ _).trans
      ((congrArg (sqz.lift ≫ ·) (postcomp_postcomp π πS rfl rfl)).trans sqz.fac_right)
  have sqy : CommSq (s ≫ pullback.snd _ _) j (pullback.lift (restrictTo intervalOne hh)
      (postcomp πS rfl) (restrictTo_postcomp πS intervalOne hh (rfl : h ≫ πS = _) rfl))
      (pullback.lift (sqz.lift ≫ postcomp π rfl) w hy) := ⟨by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [reassoc_of% sqz.fac_left, pullback.condition]
    · simp only [Category.assoc, pullback.lift_snd]
      exact sq.w⟩
  have y₁ := congrArg (· ≫ pullback.fst _ _) sqy.fac_right
  simp only [Category.assoc, pullback.lift_fst] at y₁
  have y₂ := congrArg (· ≫ pullback.snd _ _) sqy.fac_right
  simp only [Category.assoc, pullback.lift_snd] at y₂
  refine ⟨⟨⟨pullback.lift sqz.lift sqy.lift y₁.symm, pullback.hom_ext ?_ ?_, ?_⟩⟩⟩
  · rw [Category.assoc, pullback.lift_fst, sqz.fac_left]
  · rw [Category.assoc, pullback.lift_snd, sqy.fac_left]
  · rw [pullback.lift_snd_assoc, y₂]

/-- The slices under a vertex and an edge into its image map to the slices under the start and
the image of the edge by a left fibration. -/
theorem leftFibrations_leg_postcomp {B : SSet.{u}} [Quasicategory B] {πS : S ⟶ B}
    (hS : leftFibrations πS) (hπ : leftFibrations π) {d : T _⦋0⦌} {b : S _⦋0⦌}
    {g : Δ[1] ⟶ S} (hg₀ : intervalZero ≫ g = const b) (hg₁ : intervalOne ≫ g = const d ≫ π)
    {b' : Δ[0] ⟶ B} (hb' : (const b : Δ[0] ⟶ S) ≫ πS = b')
    (hg₀' : intervalZero ≫ g ≫ πS = b')
    (w : (pullback.snd (postcomp π (rfl : (const d : Δ[0] ⟶ T) ≫ π = _))
        (restrictTo intervalOne hg₁) ≫ restrictTo intervalZero hg₀) ≫ postcomp πS hb' =
      (pullback.snd _ _ ≫ postcomp πS (rfl : g ≫ πS = _)) ≫ restrictTo intervalZero hg₀') :
    leftFibrations (pullback.lift (pullback.snd _ _ ≫ restrictTo intervalZero hg₀)
      (pullback.snd _ _ ≫ postcomp πS rfl) w :
        pullback (postcomp π (rfl : (const d : Δ[0] ⟶ T) ≫ π = _))
          (restrictTo intervalOne hg₁) ⟶
          pullback (postcomp πS hb') (restrictTo intervalZero hg₀')) := by
  have h : leftFibrations (pullback.snd (postcomp π (rfl : (const d : Δ[0] ⟶ T) ≫ π = _))
      (restrictTo intervalOne hg₁)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (IsPullback.of_hasPullback _ _) (leftFibrations_postcomp hπ rfl)
  have := MorphismProperty.comp_mem (W := leftHornInclusions.{u}.rlp) _ _ h
    (leftFibrations_postcomp_restrictTo hS intervalZero hg₀ (rfl : g ≫ πS = _) hb')
  refine (?_ : pullback.lift _ _ w = _) ▸ this
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]
  · simp only [Category.assoc, pullback.lift_snd]

end Leg

/-- The slice under a strongly initial vertex is trivially fibred over the ambient object. -/
theorem trivialFibrations_forget_const_point {T : SSet.{u}} [Quasicategory T] {t : T _⦋0⦌}
    (ht : IsStronglyInitial t) :
    trivialFibrations (forget (const t : (Δ[0] : SSet.{u}) ⟶ T)) :=
  HomInitial.trivialFibrations_forget ht.isHomInitial

namespace gluing

variable {T TB : SSet.{u}} (π : T ⟶ TB) {t : T _⦋0⦌} {h : (Δ[1] : SSet.{u}) ⟶ TB}
  (hh : intervalOne ≫ h = const t ≫ π)

/-- A leg of the fibre product: an object under `t` together with an object under the edge `h`
that has the same restriction to the target of `h`. -/
noncomputable abbrev legObjects : SSet.{u} :=
  pullback (postcomp π (rfl : (const t : Δ[0] ⟶ T) ≫ π = _)) (restrictTo intervalOne hh)

/-- A leg restricted to the source of its edge. -/
noncomputable abbrev legSource {z : (Δ[0] : SSet.{u}) ⟶ TB} (hz : intervalZero ≫ h = z) :
    legObjects π hh ⟶ altSlice z :=
  pullback.snd _ _ ≫ restrictTo intervalZero hz

/-- The vertex of a leg, in `T`. -/
noncomputable abbrev legVertex : legObjects π hh ⟶ T :=
  pullback.fst _ _ ≫ forget (const t)

/-- The image in `C` of the edge part of a leg. -/
noncomputable abbrev legCylinder (πB : TB ⟶ C) : legObjects π hh ⟶ altSlice (h ≫ πB) :=
  pullback.snd _ _ ≫ postcomp πB (rfl : h ≫ πB = _)

theorem legSource_forget {z : (Δ[0] : SSet.{u}) ⟶ TB} (hz : intervalZero ≫ h = z) :
    legSource π hh hz ≫ forget z = legVertex π hh ≫ π := by
  simp only [legSource, legVertex, Category.assoc, restrictTo_forget]
  rw [← postcomp_forget π (rfl : (const t : Δ[0] ⟶ T) ≫ π = _), pullback.condition_assoc,
    restrictTo_forget]

/-- The projection of a leg to the slice under its vertex is a trivial fibration. -/
theorem trivialFibrations_fst [Quasicategory TB] :
    trivialFibrations (pullback.fst (postcomp π (rfl : (const t : Δ[0] ⟶ T) ≫ π = _))
      (restrictTo intervalOne hh)) :=
  MorphismProperty.of_isPullback (P := (monomorphisms SSet.{u}).rlp)
    (IsPullback.of_hasPullback _ _).flip (trivialFibrations_restrictTo_intervalOne hh)

/-- Legs at a strongly initial vertex lie over `T` by a trivial fibration. -/
theorem trivialFibrations_legVertex [Quasicategory T] [Quasicategory TB]
    (ht : IsStronglyInitial t) : trivialFibrations (legVertex π hh) :=
  MorphismProperty.comp_mem (W := (monomorphisms SSet.{u}).rlp) _ _
    (trivialFibrations_fst π hh) (trivialFibrations_forget_const_point ht)

variable {πB : TB ⟶ C}

theorem legSource_postcomp {z : (Δ[0] : SSet.{u}) ⟶ TB} (hz : intervalZero ≫ h = z)
    {z' : (Δ[0] : SSet.{u}) ⟶ C} (hz' : z ≫ πB = z') :
    legSource π hh hz ≫ postcomp πB hz' =
      legCylinder π hh πB ≫ restrictTo intervalZero (by rw [reassoc_of% hz, hz']) := by
  simp only [legSource, legCylinder, Category.assoc]
  rw [restrictTo_postcomp πB intervalZero hz (rfl : h ≫ πB = _) hz']

section Pair

variable {E TA TD : SSet.{u}} {pA : TA ⟶ TB} {pD : TD ⟶ TB} {a : TA _⦋0⦌} {b : TB _⦋0⦌}
  {d : TD _⦋0⦌} {f g : (Δ[1] : SSet.{u}) ⟶ TB} (hf₀ : intervalZero ≫ f = const b)
  (hf₁ : intervalOne ≫ f = const a ≫ pA) (hg₀ : intervalZero ≫ g = const b)
  (hg₁ : intervalOne ≫ g = const d ≫ pD)

/-- Two legs with edges out of one vertex and one restriction to it. -/
noncomputable abbrev pairs : SSet.{u} :=
  pullback (legSource pA hf₁ hf₀) (legSource pD hg₁ hg₀)

/-- The pair of vertices of two legs, in a fibre product. -/
noncomputable abbrev pairVertex {e₁ : E ⟶ TA} {e₂ : E ⟶ TD} (sqE : IsPullback e₁ e₂ pA pD) :
    pairs hf₀ hf₁ hg₀ hg₁ ⟶ E :=
  sqE.lift (pullback.fst _ _ ≫ legVertex pA hf₁) (pullback.snd _ _ ≫ legVertex pD hg₁) (by
    rw [Category.assoc _ (legVertex pA hf₁), Category.assoc _ (legVertex pD hg₁),
      ← legSource_forget pA hf₁ hf₀, ← legSource_forget pD hg₁ hg₀, pullback.condition_assoc])

/-- The vertices of pairs of legs at strongly initial vertices form a trivial fibration. -/
theorem trivialFibrations_pairVertex [Quasicategory TA] [Quasicategory TB] [Quasicategory TD]
    (hpD : leftFibrations pD) (ha : IsStronglyInitial a) (hb : IsStronglyInitial b)
    (hd : IsStronglyInitial d) {e₁ : E ⟶ TA} {e₂ : E ⟶ TD} (sqE : IsPullback e₁ e₂ pA pD) :
    trivialFibrations (pairVertex hf₀ hf₁ hg₀ hg₁ sqE) :=
  trivialFibrations_pullbackMap (IsPullback.of_hasPullback _ _) sqE
    (legSource_forget pA hf₁ hf₀) (legSource_forget pD hg₁ hg₀)
    (trivialFibrations_legVertex pA hf₁ ha) (trivialFibrations_forget_const_point hb)
    (trivialFibrations_legVertex pD hg₁ hd) (leftFibrations_leg_apex hpD hg₀ hg₁ _)

variable (πB)

/-- The span in `C` under two edges out of one vertex. -/
noncomputable abbrev span (hf₀ : intervalZero ≫ f = const b)
    (hg₀ : intervalZero ≫ g = const b) : pushout intervalZero.{u} intervalZero.{u} ⟶ C :=
  pushout.desc (f ≫ πB) (g ≫ πB) (by rw [reassoc_of% hf₀, reassoc_of% hg₀])

/-- The slices under a span are fibre products of the slices under its two edges. -/
theorem isPullback_span :
    IsPullback (restrictTo _ (pushout.inl_desc _ _ _ : _ ≫ span πB hf₀ hg₀ = f ≫ πB))
      (restrictTo _ (pushout.inr_desc _ _ _ : _ ≫ span πB hf₀ hg₀ = g ≫ πB))
      (restrictTo intervalZero (by rw [reassoc_of% hf₀] : intervalZero ≫ f ≫ πB = const b ≫ πB))
      (restrictTo intervalZero (by rw [reassoc_of% hg₀])) :=
  isPullback_restrictTo (IsPushout.of_hasPushout intervalZero.{u} intervalZero.{u})
    (p := span πB hf₀ hg₀) (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _) _ _

/-- The object under the span in `C` of two legs. -/
noncomputable abbrev pairCylinder :
    pairs hf₀ hf₁ hg₀ hg₁ ⟶ altSlice (span πB hf₀ hg₀) :=
  (isPullback_span πB hf₀ hg₀).lift (pullback.fst _ _ ≫ legCylinder pA hf₁ πB)
    (pullback.snd _ _ ≫ legCylinder pD hg₁ πB) (by
      rw [Category.assoc _ (legCylinder pA hf₁ πB), Category.assoc _ (legCylinder pD hg₁ πB),
        ← legSource_postcomp pA hf₁ hf₀ rfl, ← legSource_postcomp pD hg₁ hg₀ rfl,
        pullback.condition_assoc])

/-- Pairs of legs lie over the slice under their span by a trivial fibration. -/
theorem trivialFibrations_pairCylinder [Quasicategory C] [Quasicategory TB] (hA : leftFibrations (pA ≫ πB)) (hB : leftFibrations πB)
    (hD : leftFibrations (pD ≫ πB)) (hpD : leftFibrations pD) :
    trivialFibrations (pairCylinder πB hf₀ hf₁ hg₀ hg₁) :=
  trivialFibrations_pullbackMap (IsPullback.of_hasPullback _ _) (isPullback_span πB hf₀ hg₀)
    (legSource_postcomp pA hf₁ hf₀ rfl) (legSource_postcomp pD hg₁ hg₀ rfl)
    (trivialFibrations_leg hB hA a f hf₁) (trivialFibrations_postcomp_vertex hB b rfl)
    (trivialFibrations_leg hB hD d g hg₁)
    (leftFibrations_leg_postcomp hB hpD hg₀ hg₁ rfl (by rw [reassoc_of% hg₀]) _)

end Pair

end gluing

variable [Quasicategory C]

/-- **Gluing colimits**: in a fibre product of left fibrations over `C` with strongly initial
vertices along maps over `C`, one of them a left fibration, there is a strongly initial vertex if
`C` has pushouts. -/
theorem exists_isStronglyInitial_of_isPullback
    (hpush : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ C,
      ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c)
    {E TA TB TD : SSet.{u}} {πA : TA ⟶ C} {πB : TB ⟶ C} {πD : TD ⟶ C} (hA : leftFibrations πA)
    (hB : leftFibrations πB) (hD : leftFibrations πD) {pA : TA ⟶ TB} {pD : TD ⟶ TB}
    (wA : pA ≫ πB = πA) (wD : pD ≫ πB = πD) (hpD : leftFibrations pD) {a : TA _⦋0⦌}
    (ha : IsStronglyInitial a) {b : TB _⦋0⦌} (hb : IsStronglyInitial b) {d : TD _⦋0⦌}
    (hd : IsStronglyInitial d) {e₁ : E ⟶ TA} {e₂ : E ⟶ TD} (sqE : IsPullback e₁ e₂ pA pD) :
    ∃ e : E _⦋0⦌, IsStronglyInitial e := by
  have := hA.innerFibration
  have := hB.innerFibration
  have := hD.innerFibration
  have : Quasicategory TA := quasicategory_of_innerFibration πA
  have : Quasicategory TB := quasicategory_of_innerFibration πB
  have : Quasicategory TD := quasicategory_of_innerFibration πD
  obtain ⟨f, hf₀, hf₁⟩ := exists_edge_of_isStronglyInitial hb (const a ≫ pA)
  obtain ⟨g, hg₀, hg₁⟩ := exists_edge_of_isStronglyInitial hb (const d ≫ pD)
  refine (exists_isStronglyInitial_iff_of_trivialFibration
    (gluing.trivialFibrations_pairVertex hf₀ hf₁ hg₀ hg₁ hpD ha hb hd sqE)).1 ?_
  exact (exists_isStronglyInitial_iff_of_trivialFibration
    (gluing.trivialFibrations_pairCylinder πB hf₀ hf₁ hg₀ hg₁ (wA ▸ hA) hB (wD ▸ hD) hpD)).2
      (hpush _)

end InfinityCat
