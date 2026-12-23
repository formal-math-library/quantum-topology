import Canon.Lemmas.LanglandsSatake.Fibre.Constant
import Canon.Lemmas.LanglandsSatake.Fibre.SupportFunctor

/-!
# The vanishings behind restriction to a cut

Let `π : T ⟶ S` have the shifted inverse image as left adjoint of the direct image, `i : T₀ ⟶ T`
be the fibre over a point `p` and `U` the complement of the fibre. For an object constant along
`π` and one with constant direct image, precomposition with the part supported on the fibre is
bijective; nothing maps from the objects supported on the fibre to the direct images from `U`; and
a map to an object supported at `p` which is bijective by precomposition on the objects supported
there pulls back to one with the same property on the fibre. At `p` it is enough that the map from
a constant line be non-zero.

## Main results

* `LanglandsSatake.isSupportPart_counit`
* `LanglandsSatake.bijective_precomp_of_constant_push`
* `LanglandsSatake.bijective_shift_precomp`: the same for a triangle.
* `LanglandsSatake.bijective_precomp_pull`: transport along inverse image.
* `LanglandsSatake.bijective_precomp_push_point_of_isIso`
* `LanglandsSatake.bijective_precomp_push_point`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace LanglandsSatake

open ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {T T₀ S : SmoothVariety k} {U : T.obj.left.Opens}

/-- For a closed immersion `i` missing `U` whose image holds the points outside `U`, the counit
`i_! i^! M ⟶ M` is the part supported off `U`, provided the points detect zero. -/
theorem isSupportPart_counit (i : T₀ ⟶ T) [IsClosedImmersion (toSchemeHom i)]
    (hi : toSchemeHom i ⁻¹ᵁ U = ⊥)
    (hcov : ∀ x : point ⟶ T, pointImage x ∉ U → ∃ x', x' ≫ i = x)
    (det : ∀ C : H T, (∀ x : point ⟶ T, IsZero ((O.pull x).obj C)) → IsZero C) (M : H T) :
    IsSupportPart O U ((O.bangAdj i).counit.app M) := by
  refine isSupportPart_of_detect O det _ (O.vanishesOn_bang i (hi ▸ O.vanishesOn_bot _))
    fun x hx => ?_
  obtain ⟨x', rfl⟩ := hcov x hx
  have := (O.pushFullyFaithful_of_isClosedImmersion i).full
  have := (O.pushFullyFaithful_of_isClosedImmersion i).faithful
  have : (O.bang i).Full := Functor.Full.of_iso (O.bangIsoPush_of_isClosedImmersion i).some.symm
  have : (O.bang i).Faithful :=
    Functor.Faithful.of_iso (O.bangIsoPush_of_isClosedImmersion i).some.symm
  have hr : IsIso ((O.bangAdj i).unit.app ((O.pull i).obj M) ≫
      (O.pull i).map ((O.bangAdj i).counit.app M)) := by
    rw [(O.bangAdj i).right_triangle_components M]; exact IsIso.id _
  have : IsIso ((O.pull i).map ((O.bangAdj i).counit.app M)) :=
    IsIso.of_isIso_comp_left ((O.bangAdj i).unit.app ((O.pull i).obj M)) _
  exact (NatIso.isIso_map_iff (O.pullComp x' i).some _).1
    (inferInstanceAs (IsIso ((O.pull x').map ((O.pull i).map ((O.bangAdj i).counit.app M)))))

variable {O}

/-- Precomposition with the part supported off `U` is the inverse image along `i`: the one is
bijective when the other is. -/
theorem bijective_precomp_supportPart (i : T₀ ⟶ T) {Γ A K : H T} {a : Γ ⟶ A}
    (ha : IsSupportPart O U a) (hi : IsSupportPart O U ((O.bangAdj i).counit.app A))
    (hK : Function.Bijective fun x : A ⟶ K => (O.pull i).map x) :
    Function.Bijective fun x : A ⟶ K => a ≫ x := by
  let e := ha.iso hi
  let adj := O.bangAdj i
  have he : (fun x : A ⟶ K => a ≫ x) =
      (e.symm.homCongr (Iso.refl K)) ∘ (adj.homEquiv _ _).symm ∘
        fun x => (O.pull i).map x := funext fun x => by
    have ha' : e.hom ≫ adj.counit.app A = a := hi.lift_comp ha.vanishesOn a
    simp [adj.homEquiv_counit, adj.counit_naturality, ← ha', Iso.homCongr]
  rw [he]
  exact (e.symm.homCongr (Iso.refl K)).bijective.comp ((adj.homEquiv _ _).symm.bijective.comp hK)

/-- **Restriction to the fibre.** For `A` constant along `π` and `K` with constant direct image,
precomposition with the part of `A` supported on the fibre over a point is bijective on the maps
from `A` to `K`. -/
theorem bijective_precomp_of_constant_push [(O.pull (toPoint S)).Full]
    [(O.pull (toPoint S)).Faithful] (i : T₀ ⟶ T) [IsClosedImmersion (toSchemeHom i)]
    (f' : T₀ ⟶ point) (π : T ⟶ S) (p : point ⟶ S)
    (h : IsPullback (toSchemeHom i) (toSchemeHom f') (toSchemeHom π) (toSchemeHom p)) (n : ℤ)
    (adj : O.pull π ⋙ shiftFunctor (H T) n ⊣ O.push π)
    (adj₀ : O.pull f' ⋙ shiftFunctor (H T₀) n ⊣ O.push f') {A₀ : H S} {Γ A K : H T}
    (hA₀ : constantObjects O S A₀) (eA : A ≅ ((O.pull π).obj A₀)⟦n⟧)
    (hK : constantObjects O S ((O.push π).obj K)) {a : Γ ⟶ A} (ha : IsSupportPart O U a)
    (hi : IsSupportPart O U ((O.bangAdj i).counit.app A)) :
    Function.Bijective fun x : A ⟶ K => a ≫ x := by
  refine bijective_precomp_supportPart i ha hi ?_
  have hb := bijective_pull_map_of_push O i f' π p h n adj adj₀ A₀ K
    (bijective_pull_map_of_constant O p hA₀ hK)
  have he : (fun x : A ⟶ K => (O.pull i).map x) =
      (((O.pull i).mapIso eA.symm).homCongr (Iso.refl _)) ∘ (fun x => (O.pull i).map x) ∘
        eA.homCongr (Iso.refl K) := funext fun x => by
    simp [Iso.homCongr]
  rw [he]
  exact (((O.pull i).mapIso eA.symm).homCongr (Iso.refl _)).bijective.comp
    (hb.comp (eA.homCongr (Iso.refl K)).bijective)

/-- In a triangle `A ⟶ G ⟶ C ⟶` with `C` vanishing on `U` and `G` receiving nothing from such
objects, the third map is up to shift the part of `A` supported off `U`: bijectivity of
precomposition with supported parts passes to it. -/
theorem bijective_shift_precomp (D : Triangle (H T)) (hD : D ∈ distTriang _) {K : H T}
    (hC : O.vanishesOn T U D.obj₃) (hG : comesFrom O U D.obj₂)
    (hK : ∀ {Γ : H T} (a : Γ ⟶ D.obj₁), IsSupportPart O U a →
      Function.Bijective fun x : D.obj₁ ⟶ K => a ≫ x) :
    Function.Bijective fun x : D.obj₁ ⟶ K => D.mor₃ ≫ x⟦(1 : ℤ)⟧' := by
  let a : D.obj₃⟦(-1 : ℤ)⟧ ⟶ D.obj₁ := -((shiftFunctor (H T) (-1 : ℤ)).map D.mor₃ ≫
    (shiftFunctorCompIsoId (H T) (1 : ℤ) (-1) (by simp)).hom.app D.obj₁)
  have h : IsSupportPart O U a := by
    have h0 := isSupportPart_of_distTriang O _ (inv_rot_of_distTriang _ hD)
      (vanishesOn_shift O hC (-1)) hG
    exact h0
  have ha : (shiftFunctor (H T) (1 : ℤ)).map a =
      -((shiftFunctorCompIsoId (H T) (-1 : ℤ) 1 (by simp)).hom.app D.obj₃ ≫ D.mor₃) := by
    simp only [a, Functor.map_neg, Functor.map_comp, shift_shiftFunctorCompIsoId_hom_app]
    exact congrArg Neg.neg
      ((shiftFunctorCompIsoId (H T) (-1 : ℤ) 1 (by simp)).hom.naturality D.mor₃)
  let ε : (D.obj₃⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ D.obj₃ :=
    (shiftFunctorCompIsoId (H T) (-1 : ℤ) 1 (by simp)).app D.obj₃
  have he : (fun x : D.obj₁ ⟶ K => D.mor₃ ≫ x⟦(1 : ℤ)⟧' ) =
      Neg.neg ∘ (ε.homCongr (Iso.refl _)) ∘ (shiftFunctor (H T) (1 : ℤ)).map ∘
        fun x => a ≫ x := funext fun x => by
    dsimp only [Function.comp_apply]
    rw [Functor.map_comp, ha]
    simp [Iso.homCongr, ε]
  rw [he]
  exact neg_involutive.bijective.comp ((ε.homCongr (Iso.refl _)).bijective.comp
    (((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (H T) (1 : ℤ))).homEquiv.bijective).comp
      (hK a h)))

/-- **Transport along an inverse image.** If precomposition with `e₀` is bijective on the maps to
the objects vanishing on `U₀`, precomposition with its shifted inverse image along `π` is
bijective on the maps to the objects vanishing on the preimage. -/
theorem bijective_precomp_pull (π : T ⟶ S) {U₀ : S.obj.left.Opens} (n : ℤ)
    (adj : O.pull π ⋙ shiftFunctor (H T) n ⊣ O.push π) {A₀ B₀ : H S} (e₀ : A₀ ⟶ B₀)
    (h : ∀ N₀ : H S, O.vanishesOn S U₀ N₀ → Function.Bijective fun f : B₀ ⟶ N₀ => e₀ ≫ f)
    {A B : H T} (e : A ⟶ B) (eA : ((O.pull π).obj A₀)⟦n⟧ ≅ A)
    (eB : ((O.pull π).obj B₀)⟦n⟧ ≅ B)
    (he : eA.hom ≫ e = ((O.pull π).map e₀)⟦n⟧' ≫ eB.hom) {N : H T}
    (hN : O.vanishesOn T (toSchemeHom π ⁻¹ᵁ U₀) N) :
    Function.Bijective fun f : B ⟶ N => e ≫ f := by
  let cB := (eB.homCongr (Iso.refl N)).symm.trans (adj.homEquiv B₀ N)
  let cA := (eA.homCongr (Iso.refl N)).symm.trans (adj.homEquiv A₀ N)
  have hf : (fun f : B ⟶ N => e ≫ f) = cA.symm ∘ (fun g => e₀ ≫ g) ∘ cB := funext fun f => by
    refine cA.injective ?_
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    refine (congrArg (adj.homEquiv A₀ N) ?_).trans (adj.homEquiv_naturality_left e₀ _)
    simp [Iso.homCongr, reassoc_of% he]
  rw [hf]
  exact cA.symm.bijective.comp ((h _ (O.vanishesOn_push π hN)).comp cB.bijective)

/-- A map to a direct image from a point with invertible adjunct is bijective by precomposition
on the maps to the objects supported at the point. -/
theorem bijective_precomp_push_point_of_isIso (p : point ⟶ S) {U₀ : S.obj.left.Opens}
    (hp : ∀ M, IsSupportPart O U₀ ((O.bangAdj p).counit.app M)) {A₀ : H S} {V : H point}
    (e₀ : A₀ ⟶ (O.push p).obj V) [IsIso (((O.starAdj p).homEquiv A₀ V).symm e₀)] {N : H S}
    (hN : O.vanishesOn S U₀ N) :
    Function.Bijective fun f : (O.push p).obj V ⟶ N => e₀ ≫ f := by
  let g := ((O.starAdj p).homEquiv A₀ V).symm e₀
  have : IsIso g := inferInstanceAs (IsIso (((O.starAdj p).homEquiv A₀ V).symm e₀))
  have := (hp N).isIso_of_vanishesOn hN
  let i : N ≅ (O.push p).obj ((O.pull p).obj N) :=
    (asIso ((O.bangAdj p).counit.app N)).symm ≪≫
      (O.bangIsoPush_of_isClosedImmersion p).some.app _
  let P := O.push p
  let cB := ((Iso.refl (P.obj V)).homCongr i).trans
    (O.pushFullyFaithful_of_isClosedImmersion p).homEquiv.symm
  let cA := ((Iso.refl A₀).homCongr i).trans ((O.starAdj p).homEquiv A₀ _).symm
  have hf : (fun f : P.obj V ⟶ N => e₀ ≫ f) = cA.symm ∘ (fun u => g ≫ u) ∘ cB := funext fun f => by
    refine cA.injective ?_
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    have hF := (O.pushFullyFaithful_of_isClosedImmersion p).map_preimage (f ≫ i.hom)
    change ((O.starAdj p).homEquiv A₀ _).symm _ = g ≫ _
    rw [← (O.starAdj p).homEquiv_naturality_right_symm]
    congr 1
    simp [cB, Iso.homCongr, Functor.FullyFaithful.homEquiv, hF, P]
  rw [hf]
  exact cA.symm.bijective.comp (((asIso g).homFromEquiv).symm.bijective |> fun h0 =>
    (congrArg Function.Bijective (funext fun u => by simp [Iso.homFromEquiv])).mp h0 |>.comp
      cB.bijective)

/-- **A non-zero map from a constant line to one at a point.** Precomposition with it is bijective
on the maps to the objects supported at the point. -/
theorem bijective_precomp_push_point (p : point ⟶ S) {U₀ : S.obj.left.Opens}
    (hp : ∀ M, IsSupportPart O U₀ ((O.bangAdj p).counit.app M)) (l : ℤ) {A₀ : H S}
    (eA : A₀ ≅ (O.star (toPoint S)).obj (O.unitObject⟦l⟧))
    {e₀ : A₀ ⟶ (O.push p).obj (O.unitObject⟦l⟧)} (he : e₀ ≠ 0) {N : H S}
    (hN : O.vanishesOn S U₀ N) :
    Function.Bijective fun f : (O.push p).obj (O.unitObject⟦l⟧) ⟶ N => e₀ ≫ f := by
  have hc := (O.starComp p (toPoint S)).some ≪≫ eqToIso (congrArg O.star (hom_ext_point _ _)) ≪≫
    (O.star_id point).some
  let eS : (O.star p).obj A₀ ≅ O.unitObject⟦l⟧ := (O.star p).mapIso eA ≪≫ hc.app _
  let g := ((O.starAdj p).homEquiv A₀ _).symm e₀
  have : IsIso (eS.inv ≫ g) := O.isIso_of_ne_zero l _ fun h => he <| by
    have hg : g = 0 := by rw [← cancel_epi eS.inv, h, comp_zero]
    rw [← ((O.starAdj p).homEquiv A₀ _).apply_symm_apply e₀]
    change (O.starAdj p).homEquiv _ _ g = 0
    rw [hg, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  have : IsIso (((O.starAdj p).homEquiv A₀ _).symm e₀) := IsIso.of_isIso_comp_left eS.inv g
  exact bijective_precomp_push_point_of_isIso p hp e₀ hN

end LanglandsSatake

end
