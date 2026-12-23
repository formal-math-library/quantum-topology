/-
Equivariant objects from cones over the images of an object.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Merge

/-!
# Cones over the images of an object

For a weak action of a semigroup and an object `e`, an object with projections to all `T f e`
whose images are jointly fully faithful, and 1-morphisms into its images that the projections
turn into one another, has merging cells.  They are coherent when the pentagons hold.

* `HigherFusion.Reduction.MergeData.Cone`: the data.
* `HigherFusion.Reduction.MergeData.Cone.μ`: the merging cells.
* `HigherFusion.Reduction.MergeData.Cone.coherence`: their coherence.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.MergeData

variable {K : Type} [Semigroup K] {M : Type u} [Bicategory.{w, v} M] (D : MergeData K M)

/-- An object with projections to the images of `e` and compatible 1-morphisms into its own
images, the projections being jointly fully faithful after each image. -/
structure Cone (e : M) where
  /-- The object. -/
  obj : M
  /-- The 1-morphisms into the images. -/
  pt (g : K) : obj ⟶ (D.T g).obj obj
  /-- The projections. -/
  π (f : K) : obj ⟶ (D.T f).obj e
  /-- The projections are carried into each other. -/
  β {f h u : K} (p : f * h = u) : (pt h ≫ (D.T h).map (π f)) ≫ D.mApp p e ≅ π u
  /-- The images of the projections are jointly full. -/
  exists_whiskerRight {W : M} {u : K} {a b : W ⟶ (D.T u).obj obj}
    (γ : ∀ {f n : K} (p : f * u = n), a ≫ (D.T u).map (π f) ≫ D.mApp p e ≅
      b ≫ (D.T u).map (π f) ≫ D.mApp p e) :
    ∃ η : a ≅ b, ∀ {f n : K} (p : f * u = n),
      whiskerRightIso η ((D.T u).map (π f) ≫ D.mApp p e) = γ p
  /-- The images of the projections are jointly faithful. -/
  eq_of_whiskerRight {W : M} {u : K} {a b : W ⟶ (D.T u).obj obj} {η θ : a ⟶ b}
    (h : ∀ {f n : K} (p : f * u = n), η ▷ ((D.T u).map (π f) ≫ D.mApp p e) =
      θ ▷ ((D.T u).map (π f) ≫ D.mApp p e)) : η = θ

namespace Cone

variable {D} {e : M} (S : D.Cone e)

/-- The cone with its 1-morphisms, as a pointed object. -/
abbrev pointed : Pointed D.T :=
  ⟨S.obj, S.pt⟩

/-- Merging cells that are carried into the comparisons of the projections exist. -/
theorem exists_μ {g h v : K} (q : g * h = v) :
    ∃ x : D.prodPath S.pointed q ≅ S.pt v, ∀ {f d n : K} (p : f * g = d) (r : d * h = n)
      (s : f * v = n),
      waySecond (D.α p q r s e) ((D.m q).naturality (S.π f)) x (S.β s) =
        wayFirst (D.T h) (S.β p) (S.β r) := by
  have r₀ : ∀ {f n : K}, f * v = n → (f * g) * h = n := fun {f n} s ↦
    (mul_assoc f g h).trans ((congrArg (f * ·) q).trans s)
  obtain ⟨x, hx⟩ := S.exists_whiskerRight (u := v) fun {f n} s ↦
    (waySource (S.pt h) ((D.T h).map (S.pt g)) (D.α rfl q (r₀ s) s e)
        ((D.m q).naturality (S.π f))).symm ≪≫
      wayFirst (D.T h) (S.β rfl) (S.β (r₀ s)) ≪≫ (S.β s).symm ≪≫ α_ _ _ _
  refine ⟨x, fun {f d n} p r s ↦ ?_⟩
  subst p
  refine (waySecond_eq (D.α rfl q r s e) ((D.m q).naturality (S.π f)) x (S.β s)).trans ?_
  have key {x y z c a : _} (A : x ≅ y) (F : x ≅ z) (b : (c : S.obj ⟶ (D.T n).obj e) ≅ z)
      (i : c ≅ a) : A ≪≫ (A.symm ≪≫ F ≪≫ b.symm ≪≫ i) ≪≫ i.symm ≪≫ b = F := Iso.ext (by simp)
  exact (congrArg (fun z ↦ _ ≪≫ z ≪≫ _) (hx s)).trans (key _ _ _ _)

/-- The merging cell. -/
def μ {g h v : K} (q : g * h = v) : D.prodPath S.pointed q ≅ S.pt v :=
  (S.exists_μ q).choose

/-- The merging cell is carried into the comparisons of the projections. -/
theorem waySecond_μ {f g h d v n : K} (p : f * g = d) (q : g * h = v) (r : d * h = n)
    (s : f * v = n) :
    waySecond (D.α p q r s e) ((D.m q).naturality (S.π f)) (S.μ q) (S.β s) =
      wayFirst (D.T h) (S.β p) (S.β r) :=
  (S.exists_μ q).choose_spec p r s

/-- The comparison of the projections, as a merging. -/
abbrev cell {f h u : K} (p : f * h = u) :
    S.pt h ≫ (D.T h).map (S.π f) ≫ D.mApp p e ⟶ S.π u :=
  (α_ _ _ _).inv ≫ (S.β p).hom

/-- The merging cell, as a merging. -/
abbrev mergeCell {g h v : K} (q : g * h = v) :
    S.pt h ≫ (D.T h).map (S.pt g) ≫ D.mApp q S.obj ⟶ S.pt v :=
  (α_ _ _ _).inv ≫ (S.μ q).hom

/-- The defining equation of the merging cell, with mergings. -/
theorem mergeCell_spec {f g h d v n : K} (p : f * g = d) (q : g * h = v) (r : d * h = n)
    (s : f * v = n) :
    S.pt h ◁ (D.T h).map (S.pt g) ◁ ((D.T h).map ((D.T g).map (S.π f)) ◁ D.assocCell p q r s e ≫
          moveFst (D.natCell q (S.π f)) (D.mApp s e)) ≫
        mergeHead (S.mergeCell q) ((D.T v).map (S.π f) ≫ D.mApp s e) ≫ S.cell s =
      S.pt h ◁ mergeHead (mapMerge (D.T h) (S.cell p)) (D.mApp r e) ≫ S.cell r := by
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc]
  refine (waySecond_hom (D.α p q r s e) ((D.m q).naturality (S.π f)) (S.μ q) (S.β s)).trans ?_
  refine Eq.trans ?_ (wayFirst_hom (D.T h) (S.β p) (S.β r)).symm
  rw [S.waySecond_μ p q r s]
  rfl

variable (hD : ∀ ⦃g h l p a b c d e' n : K⦄ (hgh : g * h = a) (hhl : h * l = b) (hlp : l * p = c)
    (hal : a * l = d) (hgb : g * b = d) (hbp : b * p = e') (hhc : h * c = e') (hdp : d * p = n)
    (hac : a * c = n) (hge : g * e' = n) (X : M),
    D.pentRight hgh hhl hlp hal hgb hbp hhc hdp hge X =
      D.pentLeft hgh hlp hal hhc hdp hac hge X)

include hD in
/-- The pentagon next to a projection. -/
theorem pentagon_projection {f g h l u v n d y z : K} (p : g * h = u) (q : h * l = v)
    (r : u * l = n) (s : g * v = n) (hfg : f * g = d) (hdh : d * h = y) (hfu : f * u = y)
    (hyl : y * l = z) (hdv : d * v = z) (hfn : f * n = z) :
    (moveHead (mapThree (D.T l) ((D.T h).map ((D.T g).map (S.π f)) ◁
              D.assocCell hfg p hdh hfu e ≫
            moveFst (D.natCell p (S.π f)) (D.mApp hfu e))) (D.mApp hyl e) ≫
        (D.T l).map (D.mApp p S.obj) ◁ ((D.T l).map ((D.T u).map (S.π f)) ◁
            D.assocCell hfu r hyl hfn e ≫ moveFst (D.natCell r (S.π f)) (D.mApp hfn e))) ≫
        moveFst (D.assocCell p q r s S.obj) ((D.T n).map (S.π f) ≫ D.mApp hfn e) =
      (D.T l).map ((D.T h).map ((D.T g).map (S.π f))) ◁
          ((D.T l).map ((D.T h).map (D.mApp hfg e)) ◁ D.assocCell hdh q hyl hdv e ≫
            moveFst (D.natCell q (D.mApp hfg e)) (D.mApp hdv e)) ≫
        moveFst (D.natCell q ((D.T g).map (S.π f)))
          ((D.T v).map (D.mApp hfg e) ≫ D.mApp hdv e) ≫
        D.mApp q ((D.T g).obj S.obj) ◁ ((D.T v).map ((D.T g).map (S.π f)) ◁
            D.assocCell hfg s hdv hfn e ≫ moveFst (D.natCell s (S.π f)) (D.mApp hfn e)) := by
  have hα := congrArg (fun γ ↦ moveHead γ (D.mApp hfn e)) (D.α_natCell p q r s (S.π f))
  have hP := congrArg (fun γ ↦ (D.T l).map ((D.T h).map ((D.T g).map (S.π f))) ◁ γ)
    (hD hfg p q hdh hfu r s hyl hdv hfn e)
  simp only [pentLeft, pentRight, mapThree_comp, mapThree_moveFst, mapThree_whiskerLeft,
    moveHead_comp, moveHead_moveFst, moveHead_whiskerLeft, whiskerLeft_comp,
    Category.assoc] at hα hP ⊢
  rw [reassoc_of% moveFst_comm, hα, reassoc_of% hP, reassoc_of% moveFst_comm]

include hD in
/-- The coherence of the merging cells, whiskered by a projection. -/
theorem coherence_whiskerRight {f g h l u v n d y z : K} (p : g * h = u) (q : h * l = v)
    (r : u * l = n) (s : g * v = n) (hfg : f * g = d) (hdh : d * h = y) (hfu : f * u = y)
    (hyl : y * l = z) (hdv : d * v = z) (hfn : f * n = z) :
    S.pt l ◁ mergeHead (mapMerge (D.T l) (S.mergeCell p))
          (D.mApp r S.obj ≫ (D.T n).map (S.π f) ≫ D.mApp hfn e) ≫
        mergeHead (S.mergeCell r) ((D.T n).map (S.π f) ≫ D.mApp hfn e) ≫ S.cell hfn =
      S.pt l ◁ (D.T l).map (S.pt h) ◁ (D.T l).map ((D.T h).map (S.pt g)) ◁
          moveFst (D.assocCell p q r s S.obj) ((D.T n).map (S.π f) ≫ D.mApp hfn e) ≫
        S.pt l ◁ (D.T l).map (S.pt h) ◁ moveFst (D.natCell q (S.pt g))
          (D.mApp s S.obj ≫ (D.T n).map (S.π f) ≫ D.mApp hfn e) ≫
        mergeHead (S.mergeCell q)
          ((D.T v).map (S.pt g) ≫ D.mApp s S.obj ≫ (D.T n).map (S.π f) ≫ D.mApp hfn e) ≫
        mergeHead (S.mergeCell s) ((D.T n).map (S.π f) ≫ D.mApp hfn e) ≫ S.cell hfn := by
  let X₁ := (D.T h).map ((D.T g).map (S.π f)) ◁ D.assocCell hfg p hdh hfu e ≫
    moveFst (D.natCell p (S.π f)) (D.mApp hfu e)
  let X₂ := (D.T l).map ((D.T u).map (S.π f)) ◁ D.assocCell hfu r hyl hfn e ≫
    moveFst (D.natCell r (S.π f)) (D.mApp hfn e)
  have S₁ := mergeHead_eq (mapMerge_eq (D.T l) (S.mergeCell_spec hfg p hdh hfu)) (D.mApp hyl e)
  have S₂ := S.mergeCell_spec hfu r hyl hfn
  let X₃ := (D.T v).map ((D.T g).map (S.π f)) ◁ D.assocCell hfg s hdv hfn e ≫
    moveFst (D.natCell s (S.π f)) (D.mApp hfn e)
  have S₃ : S.pt v ◁ (D.T v).map (S.pt g) ◁ X₃ ≫
      mergeHead (S.mergeCell s) ((D.T n).map (S.π f) ≫ D.mApp hfn e) ≫ S.cell hfn = _ :=
    S.mergeCell_spec hfg s hdv hfn
  have S₄ := S.mergeCell_spec hdh q hyl hdv
  simp only [whiskerLeft_comp, Category.assoc] at S₄
  have key := S.pentagon_projection hD p q r s hfg hdh hfu hyl hdv hfn
  have nat : (D.T l).map ((D.T h).map (S.pt g)) ◁ (D.T l).map ((D.T h).map ((D.T g).map (S.π f))) ◁
        moveFst (D.natCell q (D.mApp hfg e)) (D.mApp hdv e) ≫
      (D.T l).map ((D.T h).map (S.pt g)) ◁
        moveFst (D.natCell q ((D.T g).map (S.π f)))
          ((D.T v).map (D.mApp hfg e) ≫ D.mApp hdv e) ≫
      moveFst (D.natCell q (S.pt g)) ((D.T v).map ((D.T g).map (S.π f)) ≫
        (D.T v).map (D.mApp hfg e) ≫ D.mApp hdv e) ≫
      D.mApp q S.obj ◁ mergeHead (mapMerge (D.T v) (S.cell hfg)) (D.mApp hdv e) =
    mergeHead (mapMerge (D.T l) (mapMerge (D.T h) (S.cell hfg)))
        (D.mApp q ((D.T d).obj e) ≫ D.mApp hdv e) ≫
      moveFst (D.natCell q (S.π d)) (D.mApp hdv e) := by
    rw [← mapMerge_comp]
    exact mergeHead_natural' ((D.T h).comp (D.T l)) (D.m q) (S.cell hfg) (D.mApp hdv e)
  let P := moveHead (mapThree (D.T l) X₁) (D.mApp hyl e) ≫ (D.T l).map (D.mApp p S.obj) ◁ X₂
  have : IsIso P := by
    dsimp only [P, X₁, X₂, moveHead, mapThree]
    infer_instance
  rw [← cancel_epi (S.pt l ◁ (D.T l).map (S.pt h) ◁ (D.T l).map ((D.T h).map (S.pt g)) ◁ P)]
  trans S.pt l ◁ (D.T l).map (S.pt h) ◁
      mergeHead (mapMerge (D.T l) (mapMerge (D.T h) (S.cell hfg)))
        ((D.T l).map (D.mApp hdh e) ≫ D.mApp hyl e) ≫
    S.pt l ◁ mergeHead (mapMerge (D.T l) (S.cell hdh)) (D.mApp hyl e) ≫ S.cell hyl
  · have S₁' : (D.T l).map (S.pt h) ◁ (D.T l).map ((D.T h).map (S.pt g)) ◁
          moveHead (mapThree (D.T l) X₁) (D.mApp hyl e) ≫
        mergeHead (mapMerge (D.T l) (S.mergeCell p))
          ((D.T l).map ((D.T u).map (S.π f)) ≫ (D.T l).map (D.mApp hfu e) ≫ D.mApp hyl e) ≫
        mergeHead (mapMerge (D.T l) (S.cell hfu)) (D.mApp hyl e) = _ := S₁
    have S₂' : S.pt l ◁ (D.T l).map (S.pt u) ◁ X₂ ≫
      mergeHead (S.mergeCell r) ((D.T n).map (S.π f) ≫ D.mApp hfn e) ≫ S.cell hfn = _ := S₂
    conv_rhs => rw [← whiskerLeft_comp_assoc, ← S₁']
    simp only [P, whiskerLeft_comp, Category.assoc]
    rw [← whiskerLeft_comp_assoc (S.pt l) ((D.T l).map (S.pt h) ◁
      (D.T l).map ((D.T h).map (S.pt g)) ◁ (D.T l).map (D.mApp p S.obj) ◁ X₂),
      mergeHead_exchange, whiskerLeft_comp_assoc, S₂']
  · symm
    have key' : P ≫ moveFst (D.assocCell p q r s S.obj)
        ((D.T n).map (S.π f) ≫ D.mApp hfn e) =
      (D.T l).map ((D.T h).map ((D.T g).map (S.π f))) ◁
          ((D.T l).map ((D.T h).map (D.mApp hfg e)) ◁ D.assocCell hdh q hyl hdv e ≫
            moveFst (D.natCell q (D.mApp hfg e)) (D.mApp hdv e)) ≫
        moveFst (D.natCell q ((D.T g).map (S.π f)))
          ((D.T v).map (D.mApp hfg e) ≫ D.mApp hdv e) ≫
        D.mApp q ((D.T g).obj S.obj) ◁ X₃ := key
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, key']
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← whiskerLeft_comp_assoc (S.pt l) ((D.T l).map (S.pt h) ◁
      (D.T l).map ((D.T h).map (S.pt g)) ◁ D.mApp q ((D.T g).obj S.obj) ◁ X₃),
      ← whiskerLeft_comp, ← moveFst_comm, whiskerLeft_comp, whiskerLeft_comp_assoc,
      reassoc_of% mergeHead_exchange, S₃, ← reassoc_of% mergeHead_exchange]
    have nat' := congrArg (fun γ ↦ S.pt l ◁ (D.T l).map (S.pt h) ◁ γ) nat
    simp only [whiskerLeft_comp] at nat'
    rw [reassoc_of% nat', ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, mergeHead_exchange,
      whiskerLeft_comp, whiskerLeft_comp_assoc, S₄]

include hD in
/-- **The merging cells are coherent when the pentagons hold.** -/
theorem coherence {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n)
    (s : g * v = n) :
    wayFirst (D.T l) (S.μ p) (S.μ r) =
      waySecond (D.α p q r s S.obj) ((D.m q).naturality (S.pt g)) (S.μ q) (S.μ s) := by
  refine Iso.ext ((cancel_epi (S.pt l ◁ ((D.T l).map (S.pt h) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
    (α_ _ _ _).inv ▷ D.mApp r S.obj) ≫ (α_ _ _ _).inv)).1 ?_)
  simp only [Category.assoc]
  refine (wayFirst_hom (D.T l) (S.μ p) (S.μ r)).symm.trans (Eq.trans ?_
    (waySecond_hom (D.α p q r s S.obj) ((D.m q).naturality (S.pt g)) (S.μ q) (S.μ s)))
  refine S.eq_of_whiskerRight fun {f z} hfn ↦ ?_
  have := S.coherence_whiskerRight hD p q r s (rfl : f * g = f * g) (rfl : f * g * h = f * g * h)
    ((congrArg (f * ·) p).symm.trans (mul_assoc f g h).symm)
    ((mul_assoc _ h l).trans ((congrArg (f * g * ·) q).trans ((mul_assoc f g v).trans
      ((congrArg (f * ·) s).trans hfn))))
    ((mul_assoc f g v).trans ((congrArg (f * ·) s).trans hfn)) hfn
  change (S.pt l ◁ mergeHead (mapMerge (D.T l) (S.mergeCell p)) (D.mApp r S.obj) ≫
      S.mergeCell r) ▷ ((D.T n).map (S.π f) ≫ D.mApp hfn e) =
    (S.pt l ◁ (D.T l).map (S.pt h) ◁ (D.T l).map ((D.T h).map (S.pt g)) ◁
        D.assocCell p q r s S.obj ≫
      S.pt l ◁ (D.T l).map (S.pt h) ◁ moveFst (D.natCell q (S.pt g)) (D.mApp s S.obj) ≫
      mergeHead (S.mergeCell q) ((D.T v).map (S.pt g) ≫ D.mApp s S.obj) ≫
      S.mergeCell s) ▷ ((D.T n).map (S.π f) ≫ D.mApp hfn e)
  rw [← cancel_mono (S.cell hfn)]
  calc _ = 𝟙 _ ⊗≫ (S.pt l ◁ mergeHead (mapMerge (D.T l) (S.mergeCell p))
          (D.mApp r S.obj ≫ (D.T n).map (S.π f) ≫ D.mApp hfn e) ≫
        mergeHead (S.mergeCell r) ((D.T n).map (S.π f) ≫ D.mApp hfn e) ≫ S.cell hfn) ⊗≫
        𝟙 _ := by simp only [mergeHead]; bicategory
    _ = _ := by
      rw [this]
      simp only [mergeHead, moveFst]
      bicategory

end Cone

end HigherFusion.Reduction.MergeData
