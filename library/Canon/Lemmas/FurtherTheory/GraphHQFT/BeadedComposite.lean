/-
A cylinder with a coupon as a composite.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.FurtherTheory.GraphHQFT.Gluing.BasePoints
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tracks
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Sum
import Canon.Lemmas.FurtherTheory.GraphHQFT.PinnedCylinder

/-!
# A cylinder with a coupon as a composite

Two cylinders over a surface with one marked point, each with one vertical arc, are composed to the
cylinder with two arcs and a coupon between them.

## Main definitions

* `FurtherTheory.GraphHQFT.beadedComposite`: the composite.

## Main results

* `FurtherTheory.GraphHQFT.nonempty_composite_beaded_iff`: over a point the coupon has the colour
  that is given by the isomorphisms of both cylinders, and no other one.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

open DefectTQFT.SurfaceModel (toProd_sub cylGluing)

variable {M : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2} {i : ℝ × ℝ → M.M}
  (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i))
  (h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism)
  {X : Type*} [TopologicalSpace X] {x : X} {G A : Type} [CommGroup G] [CommGroup A]
  (φ : FundamentalGroup.Concat X x ≃* G) (a : A) (f : C(M.M, X)) (hf : ∀ m ∈ M.basepoints, f m = x)

/-- The cylinder with one arc is the lower half of the cylinder with a coupon. -/
def lowerPart (s : ℚˣ) (c : ℚ) : (strandLine φ a hi h f hf).Part (seamLine φ a hi h f hf c) ⟨_, rfl⟩
    (cylGluing _ M).j₀ where
  isClosedEmbedding := (cylGluing _ M).isClosedEmbedding₀
  contMDiff := (cylGluing _ M).contMDiff₀
  isPreserving := (cylGluing _ M).isPreserving₀
  keepsBoundary := keepsBoundary_gluing₀ (cylGluing _ M)
  mapsTo_points := mapsTo_empty _ _
  map := ⟨_, rfl⟩
  arc _ := (0 : Fin 2)
  coupon c := c.elim0
  isPart := ⟨fun c => c.elim0, fun c => c.elim0, fun _ _ hp => (seam_arc_false hi h hp).imp
    fun _ => And.imp_right <| And.imp_right <| Or.imp_right fun h => ⟨true, upright_mem_boundary _,
      sub_upright_mem (.inl rfl) (by norm_num [level]), h⟩, fun w _ hw => congrArg f
        ((congrArg (fun w => (pair (M := M) w).2) hw).trans (toProd_sub _ M 0 (.inl rfl) w.1).2)⟩
  colourIso _ _ _ _ _ _ _ := PointedSkel.scalarIso rfl s
  colourIso_detour := by
    intros
    ext
    exact PointedSkel.hom_ext (show (s : ℚ) = 1 * (s * 1) by ring)
  colourIso_detour' := by
    intros
    ext
    exact PointedSkel.hom_ext (show (s : ℚ) = s * (1 * 1) by ring)
  hom_eq := fun {_ _ c} => c.elim0

/-- The cylinder with one arc is the upper half of the cylinder with a coupon. -/
def upperPart (s : ℚˣ) (c : ℚ) : (strandLine φ a hi h f hf).Part (seamLine φ a hi h f hf c) ⟨_, rfl⟩
    (cylGluing _ M).j₁ where
  isClosedEmbedding := (cylGluing _ M).isClosedEmbedding₁
  contMDiff := (cylGluing _ M).contMDiff₁
  isPreserving := (cylGluing _ M).isPreserving₁
  keepsBoundary := keepsBoundary_gluing₁ (cylGluing _ M)
  mapsTo_points := mapsTo_empty _ _
  map := ⟨_, rfl⟩
  arc _ := (1 : Fin 2)
  coupon c := c.elim0
  isPart := ⟨fun c => c.elim0, fun c => c.elim0, fun _ _ hp => (seam_arc_true hi h hp).imp
    fun _ => And.imp_right <| And.imp_right <| Or.imp_right fun h => ⟨false, upright_mem_boundary _,
      sub_upright_mem (.inr rfl) (by norm_num [level]), h⟩, fun w _ hw => congrArg f
        ((congrArg (fun w => (pair (M := M) w).2) hw).trans
          (toProd_sub _ M (1 / 2) (.inr rfl) w.1).2)⟩
  colourIso _ _ _ _ _ _ _ := PointedSkel.scalarIso rfl s
  colourIso_detour := by
    intros
    ext
    exact PointedSkel.hom_ext (show (s : ℚ) = 1 * (s * 1) by ring)
  colourIso_detour' := by
    intros
    ext
    exact PointedSkel.hom_ext (show (s : ℚ) = s * (1 * 1) by ring)
  hom_eq := fun {_ _ c} => c.elim0

/-- The middle of the coupon lies in the surface between both halves. -/
theorem seam_coupon_mid : (seam hi h).coupon (0 : Fin 1) (1 / 2, 1 / 2, 0) =
    (cylGluing _ M).j₀ (M.cylinderCobordism.incl₁ (i (1 / 2, 0))) :=
  (seam_coupon_false hi h (by norm_num)).trans (congrArg (cylGluing _ M).j₀
    (congrArg₂ M.slice ((congrArg _ (by norm_num)).trans (projIcc_right _)) (third_half 0)))

/-- The coupon between two cylinders with one arc. -/
def seamJunction (b : (pin hi h φ a f hf).marks) (s u r t : ℚˣ) (c : ℚ) (hc : c = r * u / t) :
    ColouredCobordism.Junction (Q := seamLine φ a hi h f hf c) (strand hi h φ a f hf s)
      (strand hi h φ a f hf u) (cylGluing _ M) (lowerPart hi h φ a f hf r c)
      (upperPart hi h φ a f hf t c) b where
  coupon := (0 : Fin 1)
  coupon_mid := by
    obtain ⟨_, rfl⟩ := b
    exact seam_coupon_mid hi h
  legs_bottom := rfl
  legs_top := rfl
  bottom_eq t ht := by
    have e := fun z => seam_coupon_false hi h (z := z) ht
    exact ⟨_, ⟨by linarith [ht.1], by linarith [ht.2]⟩, e 0, (congrArg velocity (funext e)) ▸ .rfl⟩
  top_eq t ht := by
    have e := fun z => seam_coupon_true hi h (z := z) ht
    exact ⟨_, ⟨by linarith [ht.1], by linarith [ht.2]⟩, e 0, (congrArg velocity (funext e)) ▸ .rfl⟩
  hom_eq := by
    intros
    refine PointedSkel.hom_ext (hc.trans (show (r * u / t : ℚ) = r * ((((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) * u *
      ((t⁻¹ : ℚˣ) : ℚ)) * 1 * 1 from ?_))
    simp [div_eq_mul_inv, mul_assoc]

/-- Two cylinders with one arc make up the cylinder with a coupon. -/
def beadedComposite (s u : ℚˣ) : (strand hi h φ a f hf s).Composite (strand hi h φ a f hf u)
    (beaded hi h φ a f hf (s * u : ℚˣ)) where
  toManifoldGluing := cylGluing _ M
  gluedMap := ⟨_, rfl⟩
  part₀ := lowerPart hi h φ a f hf s _
  part₁ := upperPart hi h φ a f hf 1 _
  map_eq w w' hw := congrArg f ((toProd_sub _ M 0 (.inl rfl) w.1).2.symm.trans
    ((congrArg (fun w => (pair (M := M) w).2) hw).trans (toProd_sub _ M (1 / 2) (.inr rfl) w'.1).2))
  junction b := seamJunction hi h φ a f hf b s u s 1 _ (by simp)
  bijective_arc := by
    refine ⟨?_, fun r => ?_⟩
    · rintro (r | r) (r' | r') h
      · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) r r')
      · exact absurd (show (0 : Fin 2) = 1 from h) (by decide)
      · exact absurd (show (1 : Fin 2) = 0 from h) (by decide)
      · exact congrArg Sum.inr (Subsingleton.elim (α := Fin 1) r r')
    · rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
      exacts [⟨.inl (0 : Fin 1), rfl⟩, ⟨.inr (0 : Fin 1), rfl⟩]
  bijective_coupon := by
    refine ⟨?_, fun c => ⟨.inl ⟨_, rfl⟩, Subsingleton.elim (α := Fin 1) _ _⟩⟩
    rintro (⟨_, rfl⟩ | c | c) (⟨_, rfl⟩ | c' | c') _
    all_goals first | exact c.elim0 | exact c'.elim0 | rfl
  points_eq := ⟨∅, empty_subset _, by
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro w ((⟨_, h, _⟩ | ⟨_, h, _⟩) | h) <;> exact h.elim⟩
  source_eq := by
    refine ⟨fun m => ((cylGluing _ M).incl₀_comp m).symm, ?_⟩
    rintro _ _ _ _ _ _ _ _ _ g ⟨_, _, hg⟩
    ext
    exact PointedSkel.hom_ext ((congrArg (· * (1 : ℚ))
      (PointedSkel.eqToHom_val (rfl : (⟨a⟩ : PointedSkel ℚ A) = ⟨a⟩))).trans
      ((mul_one 1).trans (mul_hom_eq_one hg).symm))
  target_eq := by
    refine ⟨fun m => ((cylGluing _ M).incl₁_comp m).symm, ?_⟩
    rintro _ _ _ _ _ _ _ _ _ g ⟨_, _, hg⟩
    ext
    exact PointedSkel.hom_ext ((congrArg (· * (1 : ℚ))
      (PointedSkel.eqToHom_val (rfl : (⟨a⟩ : PointedSkel ℚ A) = ⟨a⟩))).trans
      ((mul_one 1).trans (mul_hom_eq_one hg).symm))

section Point

/-- Two tracks that lead to the same point differ by a detour. -/
theorem exists_detour {X : Type*} [TopologicalSpace X] {x : X} {P : GGraph X x} {q q' : P.Point}
    {w : ↥P.graph.supportᶜ} (γ : Path.Homotopic.Quotient q.1 w)
    (γ' : Path.Homotopic.Quotient q'.1 w) :
    ∃ β : P.Detour q' q, Path.Homotopic.Quotient.trans β γ = γ' :=
  ⟨γ'.trans γ.symm, by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]⟩

/-- Over a point all tracks differ by the only element of the trivial group. -/
theorem differsBy_point {P Q : GGraph PUnit.{1} PUnit.unit} {h : Q.mapClass.Rep}
    {g : P.mapClass.Rep} {q : Q.Point} {p : P.Point} {w' : ↥Q.graph.supportᶜ}
    {w : ↥P.graph.supportᶜ} (γ' : Path.Homotopic.Quotient q.1 w')
    (γ : Path.Homotopic.Quotient p.1 w) (b : PUnit.{1}) : GGraph.DiffersBy pointEquiv h g γ' γ b :=
  ⟨rfl, rfl⟩

variable {hi h a} {f : C(M.M, PUnit.{1})} {hf : ∀ m ∈ M.basepoints, f m = PUnit.unit}
  {c : ℚ}

/-- The scalar of an isomorphism of colours does not depend on the tracks. -/
theorem val_colourIso_eq {P Q : ColouredXGraph (lines (1 : A →* PUnit.{1})) pointEquiv}
    (hP : ∀ {p p' r} (β : P.Detour p' p) (γ : P.Track p (.inl r)) γ' hγ b hb,
      (P.colouring.iso β γ γ' hγ b hb).hom.1 = 1)
    (hQ : ∀ {q q' r} (β : Q.Detour q' q) (γ : Q.Track q (.inl r)) γ' hγ b hb,
      (Q.colouring.iso β γ γ' hγ b hb).hom.1 = 1) {g j} (F : P.Part Q g j) {q q' : Q.Point} {r'}
    (γ' : Q.Track q (.inl r')) (γ'' : Q.Track q' (.inl r')) {p p' : P.Point} {r}
    (γ : P.Track p (.inl r)) (γ₀ : P.Track p' (.inl r)) (hr : r' = F.arc r) :
    (F.colourIso γ' γ hr 1 (differsBy_point _ _ _)).hom.1 =
      (F.colourIso γ'' γ₀ hr 1 (differsBy_point _ _ _)).hom.1 := by
  obtain ⟨β, hβ⟩ := exists_detour γ' γ''
  obtain ⟨α, hα⟩ := exists_detour γ₀ γ
  have h₁ : (F.colourIso γ'' γ hr 1 (differsBy_point _ _ _)).hom.1 =
      (Q.colouring.iso β γ' γ'' hβ 1 rfl).hom.1 *
        ((F.colourIso γ' γ hr 1 (differsBy_point _ _ _)).hom.1 * 1) := congrArg
    (fun e => e.hom.1) (F.colourIso_detour β γ' γ'' hβ γ hr 1 1 rfl
      (differsBy_point _ _ _) (differsBy_point _ _ _))
  have h₂ : (F.colourIso γ'' γ₀ hr 1 (differsBy_point _ _ _)).hom.1 =
      (F.colourIso γ'' γ hr 1 (differsBy_point _ _ _)).hom.1 *
        ((P.colouring.iso α γ₀ γ hα 1 rfl).hom.1 * 1) := congrArg
    (fun e => e.hom.1) (F.colourIso_detour' γ'' α γ₀ γ hα hr 1 1 rfl
      (differsBy_point _ _ _) (differsBy_point _ _ _))
  rw [h₂, h₁, hP, hQ]
  ring

/-- **The coupon between two cylinders** with one arc joins them if and only if it has the colour
that is given by the isomorphisms of the surface between them onto both and by those of the colours
of their arcs. -/
theorem nonempty_junction_iff {s u r t : ℚˣ} (b : (pin hi h pointEquiv a f hf).marks) :
    Nonempty (@ColouredCobordism.Junction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (strand hi h pointEquiv a f hf s) (strand hi h pointEquiv a f hf u)
      (seamLine pointEquiv a hi h f hf c) _ (cylGluing _ M)
      (lowerPart hi h pointEquiv a f hf r c) (upperPart hi h pointEquiv a f hf t c) b) ↔
        c = r * u / t := by
  refine ⟨fun ⟨J⟩ => ?_, fun hc => ⟨seamJunction hi h pointEquiv a f hf b s u r t c hc⟩⟩
  obtain ⟨m, ⟨γ⟩⟩ := (pin hi h pointEquiv a f hf).exists_track b
  obtain ⟨q, ⟨ρ⟩⟩ := (beaded hi h pointEquiv a f hf c).exists_track (.inr J.coupon)
  have e : c = r * ((((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) * u * ((t⁻¹ : ℚˣ) : ℚ)) * 1 * 1 := congrArg Subtype.val
    (J.hom_eq γ _ ((strand hi h pointEquiv a f hf s).target.mapsTrack_iff.2 rfl) _
      ((strand hi h pointEquiv a f hf u).source.mapsTrack_iff.2 rfl) ρ 1
        (fun _ => differsBy_point _ _ _) fun _ => differsBy_point _ _ _)
  simpa [div_eq_mul_inv, mul_assoc] using e

/-- If two cylinders with one arc make up the cylinder with a coupon, the coupon has the colour that
is given by the isomorphisms of both. -/
theorem eq_mul_of_composite {s u : ℚˣ}
    (F : (strand hi h pointEquiv a f hf s).Composite (strand hi h pointEquiv a f hf u)
      (beaded hi h pointEquiv a f hf c)) : c = s * u := by
  let b : (pin hi h pointEquiv a f hf).marks := ⟨i (1 / 2, 0), rfl⟩
  have a₀ : (0 : Fin 2) = F.part₀.arc (0 : Fin 1) :=
    congrArg Prod.fst (List.cons.inj ((F.junction b).legs_bottom)).1
  have a₁ : (1 : Fin 2) = F.part₁.arc (0 : Fin 1) :=
    congrArg Prod.fst (List.cons.inj ((F.junction b).legs_top)).1
  obtain ⟨m, ⟨γ⟩⟩ := (pin hi h pointEquiv a f hf).exists_track b
  let P := strand hi h pointEquiv a f hf s
  let R := strand hi h pointEquiv a f hf u
  let Q := beaded hi h pointEquiv a f hf c
  have he := PointedSkel.eqToHom_val (k := ℚ) (rfl : (⟨a⟩ : PointedSkel ℚ A) = ⟨a⟩)
  have hu := lines_unitIso_inv_val (1 : A →* PUnit.{1}) ⟨a⟩
  obtain ⟨-, h₀⟩ := F.source_eq
  obtain ⟨-, h₁⟩ := F.target_eq
  have e₀ := h₀ γ _ (P.source.mapsTrack_iff.2 rfl) _ (Q.source.mapsTrack_iff.2 rfl)
    (F.part₀.colourIso _ _ a₀ 1 (differsBy_point _ _ _) ≪≫
      (lines (1 : A →* PUnit.{1})).action.unitIso.app _).symm ⟨a₀, differsBy_point _ _ _, rfl⟩
  have e₁ := h₁ γ _ (R.target.mapsTrack_iff.2 rfl) _ (Q.target.mapsTrack_iff.2 rfl)
    (F.part₁.colourIso _ _ a₁ 1 (differsBy_point _ _ _) ≪≫
      (lines (1 : A →* PUnit.{1})).action.unitIso.app _).symm ⟨a₁, differsBy_point _ _ _, rfl⟩
  obtain ⟨q, ⟨ρ⟩⟩ := Q.exists_track (.inr ((F.junction b).coupon))
  have e := (F.junction b).hom_eq γ _ (P.target.mapsTrack_iff.2 rfl) _
    (R.source.mapsTrack_iff.2 rfl) ρ 1 (fun _ => differsBy_point _ _ _)
      fun _ => differsBy_point _ _ _
  have key : ∀ {X Y Z W : PointedSkel ℚ A} (x : X ≅ Y) (y : Z ≅ W), x.hom.1 = y.hom.1 →
      x.hom.1 * y.inv.1 = 1 := fun x y hxy => hxy ▸ congrArg Subtype.val y.hom_inv_id
  have k₀ := key _ _ (val_colourIso_eq (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) F.part₀
    (GGraph.leg ρ false (0 : Fin 1))
    (Q.source.track ((ColouredSurface.IsoOnto.refl (pin hi h pointEquiv a f hf) rfl).track γ))
    (P.target.track γ) (P.source.track γ) a₀)
  have k₁ := key _ _ (val_colourIso_eq (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) F.part₁
    (Q.target.track ((ColouredSurface.IsoOnto.refl (pin hi h pointEquiv a f hf) rfl).track γ))
    (GGraph.leg ρ true (0 : Fin 1)) (R.target.track γ) (R.source.track γ) a₁)
  have e₀' : (eqToHom (rfl : (⟨a⟩ : PointedSkel ℚ A) = ⟨a⟩)).1 * 1 = (s : ℚ) *
      (((lines (1 : A →* PUnit.{1})).action.unitIso.inv.app ⟨a⟩).1 * (F.part₀.colourIso _ _ a₀ 1
        (differsBy_point _ _ _)).inv.1) := congrArg (fun e => e.hom.1) e₀
  have e₁' : (eqToHom (rfl : (⟨a⟩ : PointedSkel ℚ A) = ⟨a⟩)).1 * 1 = (1 : ℚ) *
      (((lines (1 : A →* PUnit.{1})).action.unitIso.inv.app ⟨a⟩).1 * (F.part₁.colourIso _ _ a₁ 1
        (differsBy_point _ _ _)).inv.1) := congrArg (fun e => e.hom.1) e₁
  have e' : c = (F.part₀.colourIso (GGraph.leg ρ false (0 : Fin 1)) _ a₀ 1
      (differsBy_point _ _ _)).hom.1 * (((((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) * u) *
        (F.part₁.colourIso (GGraph.leg ρ true (0 : Fin 1)) _ a₁ 1 (differsBy_point _ _ _)).inv.1) *
          1 * 1 := congrArg Subtype.val e
  have k₂ := congrArg Subtype.val (F.part₁.colourIso
    (Q.target.track ((ColouredSurface.IsoOnto.refl (pin hi h pointEquiv a f hf) rfl).track γ))
    (R.target.track γ) a₁ 1 (differsBy_point _ _ _)).hom_inv_id
  rw [he, hu] at e₀' e₁'
  have solve : ∀ x y z v w : ℚ, x * y = 1 → z * w = 1 → z * v = 1 → 1 * 1 = (s : ℚ) * (1 * y) →
      1 * 1 = (1 : ℚ) * (1 * v) → x * (((((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) * u) * w) * 1 * 1 = s * u := by
    intro x y z v w h₁ h₂ h₃ h₄ h₅
    obtain rfl : v = 1 := by simpa using h₅.symm
    obtain rfl : z = 1 := by simpa using h₃
    obtain rfl : w = 1 := by simpa using h₂
    have hy : y ≠ 0 := right_ne_zero_of_mul_eq_one h₁
    obtain rfl : x = s := mul_right_cancel₀ hy (h₁.trans (by simpa using h₄))
    simp
  exact e'.trans (solve _ _ _ _ _ k₀ k₁ k₂ e₀' e₁')

/-- **Two cylinders over a marked point** with one arc make up the cylinder with a coupon if and
only if the coupon has the colour that is given by the isomorphisms of both. -/
theorem nonempty_composite_beaded_iff {s u : ℚˣ} :
    Nonempty ((strand hi h pointEquiv a f hf s).Composite (strand hi h pointEquiv a f hf u)
      (beaded hi h pointEquiv a f hf c)) ↔ c = s * u := by
  refine ⟨fun ⟨F⟩ => eq_mul_of_composite F, ?_⟩
  rintro rfl
  exact ⟨beadedComposite hi h pointEquiv a f hf s u⟩

end Point

end FurtherTheory.GraphHQFT
