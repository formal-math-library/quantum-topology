import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.Operators.Functor
import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.InfinityCat.Operators.TensorFunctorial

/-!
# Kernel functors commute with forgetful functors

For a symmetric monoidal functor with a right adjoint `G` and a dualisable object `b` of its
source, tensoring with the image of `b` and then applying `G` is naturally equivalent to applying
`G` and then tensoring with `b`: both are right adjoints of naturally equivalent functors.  Hence
in a square of pullbacks with base change a kernel functor followed by a pullback of its target is
a pushforward of its source followed by a kernel functor, as soon as the restricted kernel is the
pullback of a dualisable one.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main results

* `InfinityCat.Operators.areNaturallyEquivalent_push_tensor`: the projection formula at a
  dualisable object, naturally.
* `InfinityCat.Operators.areNaturallyEquivalent_kernel_square`: the square.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

open SymmetricMonoidalInfinityCategory

namespace Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})}
  {T' : (underlying D.proj : SSet.{u}) ⊗ (underlying D.proj : SSet.{u}) ⟶
    (underlying D.proj : SSet.{u})}

/-- **The projection formula at a dualisable object, naturally.** -/
theorem areNaturallyEquivalent_push_tensor (hf : IsSymmetricMonoidalFunctor C D f)
    {G : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction (underlyingFunctor hf) G) (hT : C.IsTensorProduct T)
    (hT' : D.IsTensorProduct T') {b : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hb : IsDualisable C.proj b) :
    AreNaturallyEquivalent
      ((lift (𝟙 _) (SSet.const ((underlyingFunctor hf).hom.app _ b)) ≫ T') ≫ G.hom)
      (G.hom ≫ lift (𝟙 _) (SSet.const b) ≫ T) := by
  obtain ⟨y, hy⟩ := hb
  let b' := (underlyingFunctor hf).hom.app _ b
  let y' := (underlyingFunctor hf).hom.app _ y
  have hy' : IsDualPair (homotopyIndex D.proj) (Truncated.HomotopyCategory.mk b'.1)
      (Truncated.HomotopyCategory.mk y'.1) := by
    let Φ := Truncated.mapHomotopyCategory ((truncation 2).map f)
    have hind : Φ ⋙ (homotopyIndex D.proj) = (homotopyIndex C.proj) :=
      (mapHomotopyCategory_comp_indexFunctor (projNerve D) f).trans
        (congrArg (fun g => indexFunctor (D := FinPtd.{u}) g) hf.1)
    refine isDualPair_map Φ ?_ (hind.symm ▸ hy)
    intro R S g a c φ hφ
    rw [hind] at hφ
    exact isStronglyCocartesian_map (p := projNerve C) (p' := projNerve D)
      C.isSymmetricMonoidal.isCoCartesianFibration f hf.1 hf.2 g φ hφ
  obtain ⟨P⟩ := nonempty_exactPairing_of_isDualPair (isOperatorCategory_homotopyIndex C)
    (objColour b) (objColour y) hy
  obtain ⟨P'⟩ := nonempty_exactPairing_of_isDualPair (isOperatorCategory_homotopyIndex D)
    (objColour b') (objColour y') hy'
  obtain ⟨a⟩ := exists_adjunction_of_exactPairing hT y b
  obtain ⟨a'⟩ := exists_adjunction_of_exactPairing hT' y' b'
  obtain ⟨c⟩ := InfinityCat.Adjunction.nonempty_comp (adj) a'
  -- the left adjoints agree, as the functor is monoidal
  have hleft : AreNaturallyEquivalent
      ((lift (SSet.const y) (𝟙 _) ≫ T) ≫ (underlyingFunctor hf).hom)
      ((underlyingFunctor hf).hom ≫ lift (SSet.const y') (𝟙 _) ≫ T') := by
    have h := (areNaturallyEquivalent_lift_comp_tensor hf hT hT' (SSet.const y)
      (𝟙 (underlying C.proj : SSet.{u}))).symm
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id]
    rwa [const_comp, Category.id_comp] at h
  have hright : AreNaturallyEquivalent (G.hom ≫ lift (SSet.const b) (𝟙 _) ≫ T)
      ((lift (SSet.const b') (𝟙 _) ≫ T') ≫ G.hom) :=
    a.areNaturallyEquivalent_right_comp adj c hleft
  refine ((areNaturallyEquivalent_tensor_comm hT' (𝟙 _) (SSet.const b')).comp_right G.hom).trans
    (hright.symm.trans ?_)
  exact ((areNaturallyEquivalent_tensor_comm hT (SSet.const b) (𝟙 _)).comp_left G.hom)

/-- **A kernel functor followed by a pullback of its target.**  In the squares
`q ≫ r' ≅ q₁` and `s₀ ≫ p' ≅ s₁` of pullbacks, with base change along `r` and along `p`, let the
kernel `K` restrict to the pullback of a dualisable kernel `K₀`.  Then the functor of `K`
followed by `r` is `P`, the pushforward along `p`, followed by the functor of `K₀`. -/
theorem areNaturallyEquivalent_kernel_square
    {A V W W₁ W₀ E E' : SymmetricMonoidalInfinityCategory.{u}}
    {r' : W.total ⟶ W₁.total} (hr' : IsSymmetricMonoidalFunctor W W₁ r')
    {p' : W₀.total ⟶ W₁.total} (hp' : IsSymmetricMonoidalFunctor W₀ W₁ p')
    {s₀ : E'.total ⟶ W₀.total} (hs₀ : IsSymmetricMonoidalFunctor E' W₀ s₀)
    {s₁ : E'.total ⟶ W₁.total} (hs₁ : IsSymmetricMonoidalFunctor E' W₁ s₁)
    {q : underlyingQCat A ⟶ underlyingQCat W} {q₁ : underlyingQCat A ⟶ underlyingQCat W₁}
    {q₀ : underlyingQCat V ⟶ underlyingQCat W₀} {r : underlyingQCat E ⟶ underlyingQCat E'}
    {S : underlyingQCat W ⟶ underlyingQCat E} {S₁ : underlyingQCat W₁ ⟶ underlyingQCat E'}
    {S₀ : underlyingQCat W₀ ⟶ underlyingQCat E'} {P : underlyingQCat A ⟶ underlyingQCat V}
    {P' : underlyingQCat W₁ ⟶ underlyingQCat W₀}
    (adj₁ : InfinityCat.Adjunction (underlyingFunctor hs₁) S₁)
    (adj₀ : InfinityCat.Adjunction (underlyingFunctor hs₀) S₀)
    (adj' : InfinityCat.Adjunction (underlyingFunctor hp') P')
    (hq : AreNaturallyEquivalent (q.hom ≫ (underlyingFunctor hr').hom) q₁.hom)
    (hs : AreNaturallyEquivalent ((underlyingFunctor hs₀).hom ≫ (underlyingFunctor hp').hom)
      (underlyingFunctor hs₁).hom)
    (hr : AreNaturallyEquivalent (S.hom ≫ r.hom) ((underlyingFunctor hr').hom ≫ S₁.hom))
    (hp : AreNaturallyEquivalent (q₁.hom ≫ P'.hom) (P.hom ≫ q₀.hom))
    {TW : (underlying W.proj : SSet.{u}) ⊗ (underlying W.proj : SSet.{u}) ⟶
      (underlying W.proj : SSet.{u})} (hTW : W.IsTensorProduct TW)
    {T₁ : (underlying W₁.proj : SSet.{u}) ⊗ (underlying W₁.proj : SSet.{u}) ⟶
      (underlying W₁.proj : SSet.{u})} (hT₁ : W₁.IsTensorProduct T₁)
    {T₀ : (underlying W₀.proj : SSet.{u}) ⊗ (underlying W₀.proj : SSet.{u}) ⟶
      (underlying W₀.proj : SSet.{u})} (hT₀ : W₀.IsTensorProduct T₀)
    (K : (underlying W.proj : SSet.{u}) _⦋0⦌) {K₀ : (underlying W₀.proj : SSet.{u}) _⦋0⦌}
    (hK₀ : IsDualisable W₀.proj K₀)
    (e : Edge ((underlyingFunctor hr').hom.app _ K) ((underlyingFunctor hp').hom.app _ K₀))
    (he : IsInvertibleEdge e) :
    AreNaturallyEquivalent ((q.hom ≫ (lift (𝟙 _) (SSet.const K) ≫ TW) ≫ S.hom) ≫ r.hom)
      (P.hom ≫ q₀.hom ≫ (lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ S₀.hom) := by
  let K₁ := (underlyingFunctor hr').hom.app _ K
  let T := fun (Y : SymmetricMonoidalInfinityCategory.{u})
    (t : (underlying Y.proj : SSet.{u}) ⊗ (underlying Y.proj : SSet.{u}) ⟶
      (underlying Y.proj : SSet.{u})) (x : (underlying Y.proj : SSet.{u}) _⦋0⦌) =>
    lift (𝟙 _) (SSet.const x) ≫ t
  -- pullback is monoidal
  have h₂ : AreNaturallyEquivalent (T W TW K ≫ (underlyingFunctor hr').hom)
      ((underlyingFunctor hr').hom ≫ T W₁ T₁ K₁) := by
    have h := (areNaturallyEquivalent_lift_comp_tensor hr' hTW hT₁
      (𝟙 (underlying W.proj : SSet.{u})) (SSet.const K)).symm
    rw [const_comp, Category.id_comp] at h
    rwa [show (underlyingFunctor hr').hom ≫ T W₁ T₁ K₁ =
      lift (underlyingFunctor hr').hom (SSet.const K₁) ≫ T₁ by
        simp only [T, ← Category.assoc, comp_lift, comp_const, Category.comp_id]]
  have h₃ : AreNaturallyEquivalent (T W₁ T₁ K₁)
      (T W₁ T₁ ((underlyingFunctor hp').hom.app _ K₀)) :=
    (areNaturallyEquivalent_lift (areNaturallyEquivalent_refl _)
      (areNaturallyEquivalent_const_of_edge e he)).comp_right T₁
  have h₄ : AreNaturallyEquivalent (P'.hom ≫ S₀.hom) S₁.hom :=
    adj₀.areNaturallyEquivalent_right_comp adj' adj₁ hs
  have h₅ := areNaturallyEquivalent_push_tensor hp' adj' hT₀ hT₁ hK₀
  -- the steps
  have t₁ : AreNaturallyEquivalent ((q.hom ≫ T W TW K ≫ S.hom) ≫ r.hom)
      (q₁.hom ≫ T W₁ T₁ ((underlyingFunctor hp').hom.app _ K₀) ≫ S₁.hom) := by
    refine ((hr.comp_left (q.hom ≫ T W TW K)).trans ?_)
    refine ((h₂.comp_left q.hom).comp_right S₁.hom).trans ?_
    exact ((hq.comp_right (T W₁ T₁ K₁ ≫ S₁.hom))).trans ((h₃.comp_right S₁.hom).comp_left q₁.hom)
  refine t₁.trans ?_
  refine ((h₄.symm.comp_left (q₁.hom ≫ T W₁ T₁ _))).trans ?_
  refine ((h₅.comp_left q₁.hom).comp_right S₀.hom).trans ?_
  exact hp.comp_right (T W₀ T₀ K₀ ≫ S₀.hom)

end Operators

end InfinityCat
