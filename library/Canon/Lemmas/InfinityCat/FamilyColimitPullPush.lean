import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.RelativeLeftAdjoint
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.FamilyColimitRightAdjoint
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightAdjunction
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Right adjoints of pull-push functors out of a colimit in `Pr^L`

Let `j : R ⟶ C` be a colimit in `Pr^L` of a family over a base `S`, let `e : R ⟶ M` be a
map of coCartesian fibrations over `S` with colimit preserving right adjoints on the fibres, and
let `push : M ⟶ D × S` be left adjoint over `S` to a map `pull` whose restrictions to the fibres
preserve colimits.  A colimit preserving `L : C ⟶ D` that extends `e` followed by `push` has a
colimit preserving right adjoint `d ↦ colim_s j (e_* (pull (d, s)))`.

## Main results

* `InfinityCat.IsFamilyColimit.exists_rightAdjoint_pullPush`: the right adjoint, and when it is
  fully faithful.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

open TwoCells (timesQCat)

/-- The underlying simplicial set of a quasicategory is a quasicategory. -/
local instance quasicategory_qcatPullPush (C : SSet.QCat.{u}) : Quasicategory C.obj := C.property

namespace IsFamilyColimit

/-- **The right adjoint of a pull-push functor out of a colimit in `Pr^L`.**  It comes with a
right adjoint `e'` of `e` over the base, and is fully faithful as soon as the identity is the
colimit over the base of the composites of `pull`, `e'`, `j` and `L`. -/
theorem exists_rightAdjoint_pullPush {S R M C D : SSet.QCat.{u}} {p : R.obj ⟶ S.obj}
    {j : R ⟶ C} (hj : IsFamilyColimit.{w} p j.hom) (hSC : HasColimitsOfShape S.obj C.obj)
    (hD : IsPresentable.{w} D.obj) {L : C ⟶ D} (hL : SSet.PreservesSmallColimits.{w} L.hom)
    (hSL : PreservesColimitsOfShape S.obj L.hom) {q : M.obj ⟶ S.obj}
    (hq : IsCoCartesianFibration q) (e : R ⟶ M) (he : e.hom ≫ q = p)
    (he' : ∀ x, IsCoCartesianEdge p x → IsCoCartesianEdge q (e.hom.app _ x))
    (heR : ∀ s, ∃ (_ : Quasicategory (fibre p s : SSet.{u}))
      (_ : Quasicategory (fibre q s : SSet.{u}))
      (G : (⟨(fibre q s : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre p s : SSet.{u}), inferInstance⟩),
      Nonempty (Adjunction (ObjectProperty.homMk (fibreMap e.hom he s)) G) ∧
        SSet.PreservesSmallColimits.{w} G.hom)
    {pull : timesQCat D S ⟶ M} {push : M ⟶ timesQCat D S}
    (hpush : IsRelativeLeftAdjoint q (snd D.obj S.obj) pull push)
    (hpull : ∀ s, ∃ g : D.obj ⟶ (fibre q s : SSet.{u}),
      g ≫ (fibre q s).ι = lift (𝟙 D.obj) (SSet.const s) ≫ pull.hom ∧
        SSet.PreservesSmallColimits.{w} g)
    (hLe : AreNaturallyEquivalentOver (snd D.obj S.obj) (lift (j.hom ≫ L.hom) p)
      (e.hom ≫ push.hom)) :
    ∃ (R' : D ⟶ C) (_ : InfinityCat.Adjunction L R') (e' : M ⟶ R)
      (_ : InfinityCat.Adjunction e e'), e'.hom ≫ p = q ∧
      SSet.PreservesSmallColimits.{w} R'.hom ∧
      ∀ β : (S.obj ⊗ D.obj) ⊗ Δ[1] ⟶ D.obj,
        ι₀ ≫ β = lift (snd S.obj D.obj) (fst S.obj D.obj) ≫ pull.hom ≫ e'.hom ≫ j.hom ≫ L.hom →
        ι₁ ≫ β = snd S.obj D.obj →
        (∀ d : D.obj _⦋0⦌, IsColimitCocone (lift (𝟙 S.obj) (SSet.const d) ▷ Δ[1] ≫ β) d) →
          IsFullyFaithful R'.hom := by
  obtain ⟨-, hpushq, adjP, -⟩ := hpush
  obtain ⟨-, H, H₀, H₁, -, hH⟩ := hLe
  have hLe' : AreNaturallyEquivalent (j.hom ≫ L.hom) ((e.hom ≫ push.hom) ≫ fst _ _) := by
    refine ⟨H ≫ fst _ _, ?_, ?_, fun x => ?_⟩
    · rw [← Category.assoc, H₀, lift_fst]
    · rw [← Category.assoc, H₁]
      rfl
    · obtain ⟨y, hy, hy'⟩ := hH x
      refine isInvertibleEdge_of_edge_eq ?_ (hy'.map ((fibre _ _).ι ≫ fst D.obj S.obj))
      rw [← Category.assoc, SSet.yonedaEquiv_comp, ← hy]
      rfl
  obtain ⟨e', he'p, adjE, -, -, hfibre⟩ :=
    exists_adjunction_of_fibres e he hj.1 hq he' fun s => by
      obtain ⟨a, b, G, hG, -⟩ := heR s
      exact ⟨a, b, G, hG⟩
  let swap : timesQCat S D ⟶ timesQCat D S :=
    ObjectProperty.homMk (lift (snd S.obj D.obj) (fst S.obj D.obj))
  let swap' : timesQCat D S ⟶ timesQCat S D :=
    ObjectProperty.homMk (lift (snd D.obj S.obj) (fst D.obj S.obj))
  let F₀ : R ⟶ D := ObjectProperty.homMk ((e.hom ≫ push.hom) ≫ fst D.obj S.obj)
  obtain ⟨adj₀⟩ := InfinityCat.Adjunction.nonempty_comp adjE adjP
  obtain ⟨adj⟩ := InfinityCat.Adjunction.nonempty_comp adj₀
    (InfinityCat.Adjunction.ofIso swap' swap
      (by ext n ⟨x, y⟩ ; rfl) (by ext n ⟨x, y⟩ ; rfl))
  have hF : (ObjectProperty.homMk (lift p F₀.hom) : R ⟶ timesQCat S D) = (e ≫ push) ≫ swap' := by
    refine ObjectProperty.hom_ext _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · change lift p F₀.hom ≫ fst _ _ = ((e.hom ≫ push.hom) ≫ lift _ _) ≫ fst _ _
      rw [lift_fst, Category.assoc]
      erw [lift_fst]
      exact he.symm.trans ((congrArg (e.hom ≫ ·) hpushq.symm).trans (Category.assoc _ _ _).symm)
    · change lift p F₀.hom ≫ snd _ _ = ((e.hom ≫ push.hom) ≫ lift _ _) ≫ snd _ _
      rw [lift_snd, Category.assoc (e.hom ≫ push.hom)]
      erw [lift_snd]
      rfl
  obtain ⟨R', a, hR', hff⟩ := hj.exists_rightAdjoint hSC hD hL hSL (F₀ := F₀) hLe'
    (G := swap ≫ pull ≫ e') (hF ▸ adj) fun s => by
      obtain ⟨_, _, G, ⟨hG⟩, hGc⟩ := heR s
      obtain ⟨_, hfib⟩ := hj.2.1 s
      obtain ⟨g, hg, hgc⟩ := hpull s
      obtain ⟨a'⟩ := hfibre s inferInstance inferInstance
      obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent
        (hG.areNaturallyEquivalent_right a' (areNaturallyEquivalent_refl _))
      have hc : SSet.PreservesSmallColimits.{w} (fibreMap e'.hom he'p s) :=
        (preservesSmallColimits_iff _).2 fun K hK => TwoCells.preservesColimitsOfShape_of_iso i
          (hfib.hasColimitsOfShape hK) ((preservesSmallColimits_iff _).1 hGc K hK)
      rw [show lift (SSet.const s) (𝟙 D.obj) ≫ (swap ≫ pull ≫ e').hom ≫ j.hom =
          (g ≫ fibreMap e'.hom he'p s) ≫ (fibre p s).ι ≫ j.hom by
        rw [Category.assoc, fibreMap, ← Category.assoc (Subcomplex.lift _ _), Subcomplex.lift_ι,
          Category.assoc, reassoc_of% hg]
        rfl]
      exact PresentableObj.preservesSmallColimits_comp
        (PresentableObj.preservesSmallColimits_comp hgc hc) (hj.2.2.2.2.1.1 s)
  exact ⟨R', a, e', adjE, he'p, hR', fun β β₀ => hff β (β₀.trans rfl)⟩

end IsFamilyColimit

end InfinityCat
