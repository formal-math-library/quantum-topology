import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalTransport
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.SSet.KanHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Arrows between two sections

For a map `q : E ⟶ S` and two maps `a, b : K ⟶ E` over the same map to `S`, the arrows from
`a k` to `b k` in the fibres of `q` form a simplicial set over `K`.  If `q` is a coCartesian
fibration and `a`, `b` send edges to coCartesian edges, it is a left fibration: its fibres are the
spaces of arrows in the fibres, and its sections are the arrows from `a` to `b`.

## Main definitions and results

* `InfinityCat.sectionArrows q a b`, with `exists_lift` and `hom_ext`.
* `InfinityCat.sectionArrows.leftFibrations_proj`: it is a left fibration.
* `InfinityCat.exists_vertical_comp`: families of vertical arrows compose.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

noncomputable section

namespace InfinityCat

variable {E S K L L' : SSet.{u}}

/-- The arrows from values of `a` to values of `b` at the same point, in the fibres of `q`. -/
abbrev sectionArrows (q : E ⟶ S) (a b : K ⟶ E) : SSet.{u} :=
  pullback (CartesianMonoidalCategory.lift (vertArrows.π₀ q a b) (vertArrows.π₁ q a b))
    (CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))

namespace sectionArrows

variable {q : E ⟶ S} {a b : K ⟶ E}

variable (q a b) in
/-- The point at which an arrow is taken. -/
def proj : sectionArrows q a b ⟶ K :=
  pullback.snd _ _

variable (q a b) in
/-- The vertical arrow. -/
def toVertArrows : sectionArrows q a b ⟶ vertArrows q a b :=
  pullback.fst _ _

/-- The source of a vertical arrow is taken at the point. -/
theorem toVertArrows_π₀ : toVertArrows q a b ≫ vertArrows.π₀ q a b = proj q a b := by
  have h := pullback.condition (f := CartesianMonoidalCategory.lift (vertArrows.π₀ q a b)
    (vertArrows.π₁ q a b)) (g := CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K)) =≫ fst _ _
  simpa [toVertArrows, proj] using h

/-- The target of a vertical arrow is taken at the point. -/
theorem toVertArrows_π₁ : toVertArrows q a b ≫ vertArrows.π₁ q a b = proj q a b := by
  have h := pullback.condition (f := CartesianMonoidalCategory.lift (vertArrows.π₀ q a b)
    (vertArrows.π₁ q a b)) (g := CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K)) =≫ snd _ _
  simpa [toVertArrows, proj] using h

/-- The cylinder of a family of arrows. -/
def arrow (m : L ⟶ sectionArrows q a b) : Δ[1] ⊗ L ⟶ E :=
  vertArrows.arrow (m ≫ toVertArrows q a b)

/-- The cylinder of a composite. -/
theorem arrow_comp (g : L' ⟶ L) (m : L ⟶ sectionArrows q a b) :
    arrow (g ≫ m) = Δ[1] ◁ g ≫ arrow m := by
  rw [arrow, Category.assoc, vertArrows.arrow_comp]
  rfl

/-- The cylinder starts at the value of `a`. -/
theorem endIncl_zero_arrow (m : L ⟶ sectionArrows q a b) :
    endIncl 0 L ≫ arrow m = m ≫ proj q a b ≫ a := by
  rw [arrow, vertArrows.endIncl_zero_arrow, Category.assoc, reassoc_of% toVertArrows_π₀]

/-- The cylinder ends at the value of `b`. -/
theorem endIncl_one_arrow (m : L ⟶ sectionArrows q a b) :
    endIncl 1 L ≫ arrow m = m ≫ proj q a b ≫ b := by
  rw [arrow, vertArrows.endIncl_one_arrow, Category.assoc, reassoc_of% toVertArrows_π₁]

/-- The cylinder is vertical. -/
theorem arrow_comp_proj (m : L ⟶ sectionArrows q a b) :
    arrow m ≫ q = snd _ _ ≫ m ≫ proj q a b ≫ a ≫ q := by
  rw [arrow, vertArrows.arrow_comp_proj, Category.assoc, reassoc_of% toVertArrows_π₀]

/-- A family of arrows is given by its points and its cylinder. -/
theorem exists_lift (x : L ⟶ K) (H : Δ[1] ⊗ L ⟶ E) (h₀ : endIncl 0 L ≫ H = x ≫ a)
    (h₁ : endIncl 1 L ≫ H = x ≫ b) (hq : H ≫ q = snd _ _ ≫ x ≫ a ≫ q) :
    ∃ m : L ⟶ sectionArrows q a b, m ≫ proj q a b = x ∧ arrow m = H := by
  obtain ⟨w, hw₀, hw₁, hw⟩ := vertArrows.exists_lift x x H h₀ h₁ hq
  refine ⟨pullback.lift w x (CartesianMonoidalCategory.hom_ext _ _ (by simp [hw₀])
    (by simp [hw₁])), pullback.lift_snd _ _ _, ?_⟩
  rw [arrow, toVertArrows, pullback.lift_fst, hw]

/-- Families of arrows with the same points and cylinder are equal. -/
theorem hom_ext {m m' : L ⟶ sectionArrows q a b} (h : m ≫ proj q a b = m' ≫ proj q a b)
    (ha : arrow m = arrow m') : m = m' := by
  refine pullback.hom_ext (vertArrows.hom_ext ?_ ?_ ha) h
  · rw [Category.assoc, Category.assoc]
    exact ((congrArg (m ≫ ·) toVertArrows_π₀).trans h).trans (congrArg (m' ≫ ·) toVertArrows_π₀).symm
  · rw [Category.assoc, Category.assoc]
    exact ((congrArg (m ≫ ·) toVertArrows_π₁).trans h).trans (congrArg (m' ≫ ·) toVertArrows_π₁).symm

/-- **Arrows between coCartesian sections form a left fibration.** -/
theorem leftFibrations_proj (hq : IsCoCartesianFibration q) (hab : a ≫ q = b ≫ q)
    (ha : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (a.app _ e))
    (hb : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (b.app _ e)) :
    SSet.leftFibrations (proj q a b) := by
  refine SSet.leftFibrations_of_homotopy_lift _ fun n A g w v hg hw hgw => ?_
  obtain ⟨m, hm₀, hm₁, hmg, hmw⟩ := vertArrows.exists_transport_of_objects hq.hasForwardTransport
    A.ι (w ≫ toVertArrows q a b) (H := v ≫ a ≫ q) (g := g ≫ toVertArrows q a b) v v rfl (by rw [hab])
    (by rw [Category.assoc, reassoc_of% toVertArrows_π₀, reassoc_of% hg])
    (by rw [Category.assoc, toVertArrows_π₀, hg])
    (by rw [Category.assoc, toVertArrows_π₁, hg])
    (by rw [Category.assoc, toVertArrows_π₀]; exact hw.symm)
    (by rw [Category.assoc, toVertArrows_π₁]; exact hw.symm)
    (by rw [← Category.assoc, ← Category.assoc]; exact congrArg (· ≫ _) hgw)
    (fun k => ha _) (fun k => hb _)
  refine ⟨pullback.lift m v (CartesianMonoidalCategory.hom_ext _ _ (by simp [hm₀])
    (by simp [hm₁])), pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_, pullback.lift_snd _ _ _⟩
  · rw [Category.assoc, pullback.lift_fst, hmg]
    rfl
  · rw [Category.assoc, pullback.lift_snd]
    exact hg.symm
  · rw [Category.assoc, pullback.lift_fst]
    exact hmw
  · rw [Category.assoc, pullback.lift_snd]
    exact hw.symm

end sectionArrows

/-- **Families of vertical arrows compose**: composable cylinders over a constant cylinder of the
base have a composite, the long edge of a prism over it. -/
theorem exists_vertical_comp (q : E ⟶ S) [InnerFibration q] (F G : L ⊗ Δ[1] ⟶ E) (s : L ⟶ S)
    (hF : F ≫ q = fst _ _ ≫ s) (hG : G ≫ q = fst _ _ ≫ s) (h : ι₁ ≫ F = ι₀ ≫ G) :
    ∃ P : L ⊗ Δ[2] ⟶ E, P ≫ q = fst _ _ ≫ s ∧ (L ◁ stdSimplex.δ 2) ≫ P = F ∧
      (L ◁ stdSimplex.δ 0) ≫ P = G := by
  let i := (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι
  have hP := horn₂₁.isPushout.{u}.map (tensorLeft L)
  have w : (tensorLeft L).map (stdSimplex.δ (0 : Fin 2)) ≫ F =
      (tensorLeft L).map (stdSimplex.δ (1 : Fin 2)) ≫ G := by
    change (L ◁ _) ≫ _ = (L ◁ _) ≫ _
    rw [SSet.KanHomotopy.whiskerLeft_δ_zero, SSet.KanHomotopy.whiskerLeft_δ_one, Category.assoc,
      Category.assoc, h]
  let c₁ : L ⊗ (Λ[2, 1] : SSet.{u}) ⟶ E := hP.desc F G w
  have hc₀₁ : (L ◁ horn₂₁.ι₀₁) ≫ c₁ = F := hP.inl_desc _ _ w
  have hc₁₂ : (L ◁ horn₂₁.ι₁₂) ≫ c₁ = G := hP.inr_desc _ _ w
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (⊥ : L.Subcomplex).ι i
  let c₂ : ((⊥ : L.Subcomplex) : SSet.{u}) ⊗ Δ[2] ⟶ E :=
    { app := fun m ↦ ↾fun x ↦ (x.1.2 : False).elim
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.1.2 : False).elim }
  let top : sq.pt ⟶ E := sq.isPushout.desc c₁ c₂
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.1.2 : False).elim)
  have hl : HasLiftingProperty sq.ι q := innerAnodyneExtensions_pushoutObjObjι sq
    (innerAnodyneExtensions.horn_ι (i := (1 : Fin 3)) (by decide) (by decide)) _
    (mem_innerFibrations q)
  have sqc : CommSq top sq.ι q (fst L _ ≫ s) := ⟨by
    apply sq.hom_ext
    · rw [← Category.assoc, sq.isPushout.inl_desc, sq.inl_ι_assoc]
      refine hP.hom_ext ?_ ?_
      · change (L ◁ _) ≫ _ = (L ◁ _) ≫ _
        rw [reassoc_of% hc₀₁, hF]
        exact rfl
      · change (L ◁ _) ≫ _ = (L ◁ _) ≫ _
        rw [reassoc_of% hc₁₂, hG]
        exact rfl
    · exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.1.2 : False).elim⟩
  have hK : (L ◁ i) ≫ sqc.lift = c₁ := by
    have e : sq.inl ≫ sq.ι = L ◁ i := sq.inl_ι
    rw [← e, Category.assoc, sqc.fac_left]
    exact sq.isPushout.inl_desc _ _ _
  refine ⟨sqc.lift, sqc.fac_right, ?_, ?_⟩
  · rw [← horn.ι_ι 1 2 (by simp), MonoidalCategory.whiskerLeft_comp_assoc, hK, ← horn₂₁.ι₀₁, hc₀₁]
  · rw [← horn.ι_ι 1 0 (by simp), MonoidalCategory.whiskerLeft_comp_assoc, hK, ← horn₂₁.ι₁₂, hc₁₂]

end InfinityCat
