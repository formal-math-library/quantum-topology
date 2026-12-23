import Canon.Lemmas.CategoryTheory.FiberedCategory.FreeSpan
import Canon.Lemmas.InfinityCat.CommutativeModules.HomotopyCategory

/-!
# Free arrows in the homotopy category of a module

In the homotopy category of a module `(s, r)` over `q` an arrow with cocartesian image in the
fibre product of the bases is cocartesian as soon as its composite with a cocartesian arrow that
sends no point to the marked one is.  So an arrow is free with respect to a span as soon as its
transport to the set without points is free with respect to the transport of the span: freeness
is detected on the underlying infinity-category (Lurie, *Higher algebra*, Definition 4.5.1.3 and
Proposition 4.2.4.2).

## Main results

* `InfinityCat.IsCommutativeModule.isStronglyCocartesian_of_comp_avoidsMarked`
* `InfinityCat.IsCommutativeModule.isFreeSpan_of_forget`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CategoryTheory.Functor
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

open HomotopyAction CategoryTheory.SegalAction

/-- Maps that send no point to the marked one compose. -/
theorem MarkedFin.avoidsMarked.comp {x y z : MarkedFin.{u} Unit} {f : x ⟶ y} {g : y ⟶ z}
    (hf : MarkedFin.avoidsMarked f) (hg : MarkedFin.avoidsMarked g) :
    MarkedFin.avoidsMarked (f ≫ g) := fun i => by
  rw [MarkedFin.comp_apply]
  rcases hfi : f i with _ | ⟨⟩ | j
  · exact nofun
  · exact absurd hfi (hf i)
  · exact hg j

/-- Two maps to the set without points that send no point to the marked one are equal. -/
theorem MarkedFin.avoidsMarked.hom_ext {x y : MarkedFin.{u} Unit} (hy : y = MarkedFin.of 0)
    {f g : x ⟶ y} (hf : MarkedFin.avoidsMarked f) (hg : MarkedFin.avoidsMarked g) : f = g := by
  subst hy
  funext i
  rcases hfi : f i with _ | ⟨⟩ | j
  · rcases hgi : g i with _ | ⟨⟩ | j
    · rfl
    · exact absurd hgi (hg i)
    · exact j.elim0
  · exact absurd hfi (hf i)
  · exact j.elim0

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (h : IsCommutativeModule q s r)

namespace IsCommutativeModule

/-- The image of an arrow to an object over the set without points is the arrow of the fibre
product of the bases over the same map. -/
theorem map_toPairsHo_eq_of_pt_zero {X m : ((truncation 2).obj M).HomotopyCategory}
    (hm : (h.toPairsHo ⋙ pairsIndex q).obj m = MarkedFin.of 0) (φ : X ⟶ m)
    (g : h.toPairsHo.obj X ⟶ h.toPairsHo.obj m)
    (hg : (pairsIndex q).map g = (h.toPairsHo ⋙ pairsIndex q).map φ) :
    h.toPairsHo.map φ = g := by
  let P := h.toPairsHo ⋙ pairsIndex q
  obtain ⟨J, G, τ, hJ, hτ, hG⟩ := h.exists_segal_homotopy 0
  let t : MarkedFin.of.{u} (ι := Unit) 0 ⟶ MarkedFin.of 0 := fun _ => MarkedPos.base
  have ht : t = 𝟙 _ := funext fun i => Fin.elim0 i
  have hη : P.IsStronglyCocartesian t (𝟙 m) := by
    rw [ht]
    have : P.IsHomLift (𝟙 (MarkedFin.of.{u} (ι := Unit) 0)) (𝟙 m) := IsHomLift.id hm
    exact IsStronglyCocartesian.of_isIso P _ _
  have hA : (pairsIndex q).IsHomLift ((pairsIndex q).map g ≫ eqToHom hm) g :=
    inferInstance
  have hm' : P.IsHomLift (((pairsIndex q).map g ≫ eqToHom hm) ≫ t) φ := by
    rw [ht, Category.comp_id, hg]
    exact inferInstanceAs (P.IsHomLift (P.map φ ≫ eqToHom hm) φ)
  obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := existsUnique_lift_of_equivalence t J G τ hτ
    (fun x _ f => h.exists_cocartesian_homotopy x f)
    (fun f _ _ ψ hψ => h.map_cocartesian_homotopy f ψ hψ) (𝟙 m) hη
    ((pairsIndex q).map g ≫ eqToHom hm) g φ hA hm'
  rw [← hχ, ← hχ', Category.comp_id]

/-- An arrow to an object over the set without points lifts along a cocartesian arrow when both
send no point to the marked one, with any such image in the fibre product of the bases. -/
theorem exists_lift_of_avoidsMarked {X Y m : ((truncation 2).obj M).HomotopyCategory}
    (hm : (h.toPairsHo ⋙ pairsIndex q).obj m = MarkedFin.of 0) {η : Y ⟶ m}
    (hηc : (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      ((h.toPairsHo ⋙ pairsIndex q).map η) η)
    (hη : MarkedFin.avoidsMarked ((h.toPairsHo ⋙ pairsIndex q).map η))
    (g : h.toPairsHo.obj X ⟶ h.toPairsHo.obj Y) (hg : MarkedFin.avoidsMarked ((pairsIndex q).map g))
    (φ : X ⟶ m) (hφ : MarkedFin.avoidsMarked ((h.toPairsHo ⋙ pairsIndex q).map φ)) :
    ∃ χ : X ⟶ Y, h.toPairsHo.map χ = g ∧ χ ≫ η = φ := by
  have := h.isStronglyCartesian_homotopy η hη hηc
  have e : h.toPairsHo.map φ = g ≫ h.toPairsHo.map η := h.map_toPairsHo_eq_of_pt_zero hm φ _ (by
    rw [(pairsIndex q).map_comp]
    exact MarkedFin.avoidsMarked.hom_ext hm (hg.comp hη) hφ)
  refine ⟨IsStronglyCartesian.map h.toPairsHo (h.toPairsHo.map η) η e φ, ?_,
    IsStronglyCartesian.fac h.toPairsHo (h.toPairsHo.map η) η e φ⟩
  exact (IsHomLift.eq_of_isHomLift h.toPairsHo g _).symm

/-- An arrow with cocartesian image in the fibre product of the bases is cocartesian if its
composite with a cocartesian arrow that sends no point to the marked one is. -/
theorem isStronglyCocartesian_of_comp_avoidsMarked
    {x y m : ((truncation 2).obj M).HomotopyCategory} {f : x ⟶ y} {η : y ⟶ m}
    (hf : (pairsIndex q).IsStronglyCocartesian ((pairsIndex q).map (h.toPairsHo.map f))
      (h.toPairsHo.map f))
    (hηc : (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      ((h.toPairsHo ⋙ pairsIndex q).map η) η)
    (hη : MarkedFin.avoidsMarked ((h.toPairsHo ⋙ pairsIndex q).map η))
    (hc : (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      ((h.toPairsHo ⋙ pairsIndex q).map (f ≫ η)) (f ≫ η)) :
    (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      ((h.toPairsHo ⋙ pairsIndex q).map f) f := by
  let P := h.toPairsHo ⋙ pairsIndex q
  obtain ⟨y', f', hf'⟩ := h.exists_cocartesian_homotopy x (P.map f)
  have hf'' := isStronglyCocartesian_map_self P _ f' hf'
  have hy : P.obj y' = P.obj y := IsHomLift.codomain_eq P (P.map f) f'
  let ψ : y' ⟶ y := IsStronglyCocartesian.map P (P.map f) f' (Category.comp_id _).symm f
  have hψ : f' ≫ ψ = f := IsStronglyCocartesian.fac P _ f' (Category.comp_id _).symm f
  have hψb : P.map ψ = eqToHom hy := by
    have := IsHomLift.fac' P (𝟙 (P.obj y)) ψ
    simpa using this
  have : IsIso ((pairsIndex q).map (h.toPairsHo.map ψ)) := by
    change IsIso (P.map ψ)
    rw [hψb]
    infer_instance
  have : IsIso (h.toPairsHo.map ψ) := by
    have h₁ : (pairsIndex q).IsStronglyCocartesian ((pairsIndex q).map (h.toPairsHo.map f'))
        (h.toPairsHo.map f') := h.map_cocartesian_homotopy _ f' hf''
    rw [← hψ, h.toPairsHo.map_comp] at hf
    exact isIso_of_isStronglyCocartesian_map (pairsIndex q)
      (isStronglyCocartesian_map_of_comp (pairsIndex q) h₁ hf)
  have hψη : MarkedFin.avoidsMarked (P.map (ψ ≫ η)) := by
    rw [P.map_comp]
    have : IsIso (P.map ψ) := by rw [hψb]; infer_instance
    exact MorphismProperty.RespectsIso.precomp MarkedFin.avoidsMarked _ _ hη
  have h₂ : P.IsStronglyCocartesian (P.map (ψ ≫ η)) (ψ ≫ η) := by
    refine isStronglyCocartesian_map_of_comp P hf'' ?_
    rw [← Category.assoc, hψ]
    exact hc
  have h₃ := h.isStronglyCartesian_homotopy η hη hηc
  have h₄ := h.isStronglyCartesian_homotopy (ψ ≫ η) hψη h₂
  rw [h.toPairsHo.map_comp] at h₄
  have : h.toPairsHo.IsStronglyCartesian (h.toPairsHo.map ψ) ψ :=
    IsStronglyCartesian.of_comp (p := h.toPairsHo) (f := h.toPairsHo.map ψ)
      (g := h.toPairsHo.map η) (φ := ψ) (ψ := η)
  have : IsIso ψ := IsStronglyCartesian.isIso_of_base_isIso h.toPairsHo (h.toPairsHo.map ψ) ψ
  have := isStronglyCocartesian_map_comp P hf'' (isStronglyCocartesian_map_of_isIso P ψ)
  rwa [hψ] at this

/-- **Freeness is detected on the underlying infinity-category**: an arrow is free with respect
to a span if its transport to the set without points is free with respect to the transport of
the span. -/
theorem isFreeSpan_of_forget
    {z u a y z₀ u₀ a₀ y₀ : ((truncation 2).obj M).HomotopyCategory} {lf : z ⟶ u} {la : z ⟶ a}
    {φ : y ⟶ u} {lf₀ : z₀ ⟶ u₀} {la₀ : z₀ ⟶ a₀} {φ₀ : y₀ ⟶ u₀}
    (h₀ : IsFreeSpan (pairsIndex q) h.toPairsHo lf₀ la₀ φ₀)
    {gy : y ⟶ y₀} {g : z ⟶ z₀} {gu : u ⟶ u₀} {ga : a ⟶ a₀}
    (hy₀ : (h.toPairsHo ⋙ pairsIndex q).obj y₀ = MarkedFin.of 0)
    (hu₀ : (h.toPairsHo ⋙ pairsIndex q).obj u₀ = MarkedFin.of 0)
    [IsIso (h.toPairsHo.map φ)] [IsIso (h.toPairsHo.map φ₀)]
    (hlf : (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      ((h.toPairsHo ⋙ pairsIndex q).map lf) lf)
    (hlfm : MarkedFin.avoidsMarked ((h.toPairsHo ⋙ pairsIndex q).map lf))
    (hlf₀ : (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      ((h.toPairsHo ⋙ pairsIndex q).map lf₀) lf₀)
    (hlf₀m : MarkedFin.avoidsMarked ((h.toPairsHo ⋙ pairsIndex q).map lf₀))
    (hla : (pairsIndex q).IsStronglyCocartesian ((pairsIndex q).map (h.toPairsHo.map la))
      (h.toPairsHo.map la))
    (hgy : (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      ((h.toPairsHo ⋙ pairsIndex q).map gy) gy)
    (hgym : MarkedFin.avoidsMarked ((h.toPairsHo ⋙ pairsIndex q).map gy))
    (hg : (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      ((h.toPairsHo ⋙ pairsIndex q).map g) g)
    (hgm : MarkedFin.avoidsMarked ((h.toPairsHo ⋙ pairsIndex q).map g))
    (hgu : (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      ((h.toPairsHo ⋙ pairsIndex q).map gu) gu)
    (hgum : MarkedFin.avoidsMarked ((h.toPairsHo ⋙ pairsIndex q).map gu))
    (hga : (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      ((h.toPairsHo ⋙ pairsIndex q).map ga) ga)
    (hgam : MarkedFin.avoidsMarked ((h.toPairsHo ⋙ pairsIndex q).map ga))
    (sqf : g ≫ lf₀ = lf ≫ gu) (sqa : g ≫ la₀ = la ≫ ga) (sq : gy ≫ φ₀ = φ ≫ gu) :
    IsFreeSpan (pairsIndex q) h.toPairsHo lf la φ := by
  let Q := h.toPairsHo
  let I := pairsIndex q
  let P := Q ⋙ I
  have hQ : ∀ {x x' : ((truncation 2).obj M).HomotopyCategory} {f : x ⟶ x'},
      P.IsStronglyCocartesian (P.map f) f → I.IsStronglyCocartesian (I.map (Q.map f)) (Q.map f) :=
    fun {_ _ f} hf => h.map_cocartesian_homotopy _ f hf
  obtain ⟨w₀, c₀, α₀, hc₀, hα₀, hαa₀, hcf₀⟩ := h₀
  -- the pair over the source of the span and the object over the empty set
  obtain ⟨J, G, τ, -, hτ, hG⟩ := h.exists_segal_homotopy (P.obj z).card
  let O : I.Fiber (MarkedFin.of (P.obj z).card) × P.Fiber (MarkedFin.of 0) :=
    (Fiber.mk (rfl : I.obj (Q.obj z) = _), Fiber.mk hy₀)
  let K := ((J ⋙ fiberMap Q I (MarkedFin.of (P.obj z).card)).prod' G).objPreimage O
  let e := ((J ⋙ fiberMap Q I (MarkedFin.of (P.obj z).card)).prod' G).objObjPreimageIso O
  let w := Fiber.fiberInclusion.obj (J.obj K)
  let β : Q.obj w ⟶ Q.obj z := Fiber.fiberInclusion.map e.hom.1
  have : IsIso e.hom.1 := ((CategoryTheory.Prod.fst _ _).mapIso e).isIso_hom
  have : IsIso e.hom.2 := ((CategoryTheory.Prod.snd _ _).mapIso e).isIso_hom
  have : IsIso β := inferInstanceAs (IsIso (Fiber.fiberInclusion.map e.hom.1))
  let i₂ : Fiber.fiberInclusion.obj (G.obj K) ⟶ y₀ := Fiber.fiberInclusion.map e.hom.2
  have : IsIso i₂ := Functor.map_isIso Fiber.fiberInclusion e.hom.2
  let c₁ : w ⟶ y₀ := τ.app K ≫ i₂
  have hc₁ : P.IsStronglyCocartesian (P.map c₁) c₁ :=
    isStronglyCocartesian_map_comp P (isStronglyCocartesian_map_self P _ _ (hτ K))
      (isStronglyCocartesian_map_of_isIso P _)
  have hc₁m : MarkedFin.avoidsMarked (P.map c₁) := by
    have := (hτ K).toIsHomLift
    have e₁ := IsHomLift.fac' P (fun _ => MarkedPos.base :
      MarkedFin.of.{u} (ι := Unit) (P.obj z).card ⟶ MarkedFin.of 0) (τ.app K)
    change MarkedFin.avoidsMarked (P.map (τ.app K ≫ i₂))
    rw [P.map_comp, e₁]
    refine MorphismProperty.RespectsIso.postcomp MarkedFin.avoidsMarked _ _ ?_
    refine MorphismProperty.RespectsIso.precomp MarkedFin.avoidsMarked _ _ ?_
    exact MorphismProperty.RespectsIso.postcomp MarkedFin.avoidsMarked _ _ fun _ => nofun
  have hβm : ∀ {x : MarkedFin.{u} Unit} {f : I.obj (Q.obj z) ⟶ x},
      MarkedFin.avoidsMarked f → MarkedFin.avoidsMarked (I.map β ≫ f) := fun hf =>
    MorphismProperty.RespectsIso.precomp MarkedFin.avoidsMarked _ _ hf
  -- the arrow to the object
  let b : Q.obj w ⟶ Q.obj y := β ≫ Q.map lf ≫ inv (Q.map φ)
  have hbc : I.IsStronglyCocartesian (I.map b) b :=
    isStronglyCocartesian_map_comp I (isStronglyCocartesian_map_of_isIso I _)
      (isStronglyCocartesian_map_comp I (hQ hlf) (isStronglyCocartesian_map_of_isIso I _))
  have hbm : MarkedFin.avoidsMarked (I.map b) := by
    rw [I.map_comp, I.map_comp]
    exact hβm (MorphismProperty.RespectsIso.postcomp MarkedFin.avoidsMarked _ _ hlfm)
  obtain ⟨c, hcb, hc⟩ := h.exists_lift_of_avoidsMarked hy₀ hgy hgym b hbm c₁ hc₁m
  have hcc : P.IsStronglyCocartesian (P.map c) c :=
    h.isStronglyCocartesian_of_comp_avoidsMarked (hcb.symm ▸ hbc) hgy hgym (hc.symm ▸ hc₁)
  -- the arrow to the source of the span
  have hη : P.IsStronglyCocartesian (P.map (lf ≫ gu)) (lf ≫ gu) :=
    isStronglyCocartesian_map_comp P hlf hgu
  have hηm : MarkedFin.avoidsMarked (P.map (lf ≫ gu)) := by
    rw [P.map_comp]
    exact hlfm.comp hgum
  obtain ⟨α, hαb, hα⟩ := h.exists_lift_of_avoidsMarked hu₀ hη hηm β
    (Category.comp_id (I.map β) ▸ hβm fun i => nofun) (c₁ ≫ φ₀) (by
      rw [P.map_comp]
      have : IsIso (P.map φ₀) := inferInstanceAs (IsIso (I.map (Q.map φ₀)))
      exact MorphismProperty.RespectsIso.postcomp MarkedFin.avoidsMarked _ _ hc₁m)
  -- the arrow to the pair over the empty set
  have : IsIso (P.map α₀) := inferInstanceAs (IsIso (I.map (Q.map α₀)))
  have : IsIso (P.map φ₀) := inferInstanceAs (IsIso (I.map (Q.map φ₀)))
  have hc₀m : MarkedFin.avoidsMarked (P.map c₀) := by
    have e₀ : P.map c₀ = P.map α₀ ≫ P.map lf₀ ≫ inv (P.map φ₀) := by
      rw [← Category.assoc, IsIso.eq_comp_inv, ← P.map_comp, ← P.map_comp, hcf₀]
    rw [e₀]
    exact MorphismProperty.RespectsIso.precomp MarkedFin.avoidsMarked _ _
      (MorphismProperty.RespectsIso.postcomp MarkedFin.avoidsMarked _ _ hlf₀m)
  let b₀ : Q.obj w ⟶ Q.obj w₀ := β ≫ Q.map g ≫ inv (Q.map α₀)
  have hb₀m : MarkedFin.avoidsMarked (I.map b₀) := by
    rw [I.map_comp, I.map_comp]
    exact hβm (MorphismProperty.RespectsIso.postcomp MarkedFin.avoidsMarked _ _ hgm)
  obtain ⟨gw, hgwb, hgw⟩ := h.exists_lift_of_avoidsMarked hy₀ hc₀ hc₀m b₀ hb₀m c₁ hc₁m
  have hgwc : P.IsStronglyCocartesian (P.map gw) gw := by
    refine h.isStronglyCocartesian_of_comp_avoidsMarked (hgwb.symm ▸ ?_) hc₀ hc₀m
      (hgw.symm ▸ hc₁)
    exact isStronglyCocartesian_map_comp I (isStronglyCocartesian_map_of_isIso I _)
      (isStronglyCocartesian_map_comp I (hQ hg) (isStronglyCocartesian_map_of_isIso I _))
  have hαg : gw ≫ α₀ = α ≫ g := by
    have eq : Q.map (gw ≫ α₀) = Q.map (α ≫ g) := by simp [Q, hgwb, hαb, b₀]
    have := h.isStronglyCartesian_homotopy lf₀ hlf₀m hlf₀
    have : Q.IsHomLift (Q.map (α ≫ g)) (gw ≫ α₀) := eq ▸ IsHomLift.map Q _
    refine IsStronglyCartesian.ext Q (Q.map lf₀) lf₀ (Q.map (α ≫ g)) ?_
    rw [Category.assoc, Category.assoc, ← hcf₀, reassoc_of% hgw, sqf, hα]
  refine ⟨w, c, α, hcc, by rw [hαb]; infer_instance, ?_, ?_⟩
  · refine h.isStronglyCocartesian_of_comp_avoidsMarked ?_ hga hgam ?_
    · rw [Q.map_comp, hαb]
      exact isStronglyCocartesian_map_comp I (isStronglyCocartesian_map_of_isIso I _) hla
    · rw [Category.assoc, ← sqa, ← Category.assoc, ← hαg, Category.assoc]
      exact isStronglyCocartesian_map_comp P hgwc hαa₀
  · have eq : Q.map (c ≫ φ) = Q.map (α ≫ lf) := by simp [Q, hcb, hαb, b]
    have := h.isStronglyCartesian_homotopy gu hgum hgu
    have : Q.IsHomLift (Q.map (α ≫ lf)) (c ≫ φ) := eq ▸ IsHomLift.map Q _
    refine IsStronglyCartesian.ext Q (Q.map gu) gu (Q.map (α ≫ lf)) ?_
    rw [Category.assoc, Category.assoc, ← sq, reassoc_of% hc, hα]

end IsCommutativeModule

end InfinityCat
