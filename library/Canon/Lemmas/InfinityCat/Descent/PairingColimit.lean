import Canon.Lemmas.InfinityCat.Descent.IntervalDescent
import Canon.Lemmas.InfinityCat.Descent.PairingSections
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.SliceLifting

/-!
# A colimit of initial vertices gives an initial pairing

Let `q : E ⟶ A ⊗ K` be a left fibration and `f` a map from the intervals of `K` to `E` over a
functor `U : Kᵒᵖ ⟶ A` at the left ends, with initial values at the intervals of length zero.  A
colimit cocone of `U`, with vertex `e`, lifts to a section `s₀` of `q` over `e`, by descent along
right ends, and this pair is initial among the pairs of an object `a` of `A` and a section of `q`
over it: boundaries of such pairs are moved to boundaries of cocones of `U` by the initial values,
filled, and moved back (compare Lurie, *Higher algebra*, Lemma 4.7.4.19 and Section 5.2.1).

## Main definitions and results

* `InfinityCat.IsInitialPairing`, `InfinityCat.isInitialPairing_of_cocone`,
  `InfinityCat.exists_isInitialPairing`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open MonoidalClosed SSet.Intervals

namespace InfinityCat

variable {A E K : SSet.{u}}

/-- The pair of a vertex `e` of `A` and a section `s₀` of `q` over it is an *initial pairing*:
every boundary of such pairs that starts at it has a filler. -/
def IsInitialPairing (q : E ⟶ A ⊗ K) (e : A _⦋0⦌) (s₀ : K ⟶ E) : Prop :=
  s₀ ≫ q = lift (SSet.const e) (𝟙 K) ∧
    ∀ (n : ℕ) (a : (∂Δ[n + 1] : SSet.{u}) ⟶ A) (S : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ E),
      S ≫ q = lift (snd _ _ ≫ a) (fst _ _) → a.app _ (boundaryVertex n 0) = e →
      lift (𝟙 K) (SSet.const (boundaryVertex n 0)) ≫ S = s₀ →
        ∃ (b : Δ[n + 1] ⟶ A) (S' : K ⊗ Δ[n + 1] ⟶ E),
          ∂Δ[n + 1].ι ≫ b = a ∧ K ◁ ∂Δ[n + 1].ι ≫ S' = S ∧
            S' ≫ q = lift (snd _ _ ≫ b) (fst _ _)

variable {q : E ⟶ A ⊗ K}

/-- A cocone of the functor of the left ends lifts to a section over its vertex. -/
theorem exists_pairing_of_cocone (hq : leftFibrations q)
    (h : (reindexing SimplexCategory.rev).obj K ⊗ Δ[1] ⟶ A) (e : A _⦋0⦌)
    (he : ι₁ ≫ h = SSet.const e) (f : edgewiseSubdivision.obj K ⟶ E)
    (hf : f ≫ q = lift (leftEnds K ≫ ι₀ ≫ h) (edgewiseSubdivision.toSelf K)) :
    ∃ (s₀ : K ⟶ E) (H₀ : Δ[1] ⊗ edgewiseSubdivision.obj K ⟶ E),
      s₀ ≫ q = lift (SSet.const e) (𝟙 K) ∧
        H₀ ≫ q = lift (lift (snd _ _ ≫ leftEnds K) (fst _ _) ≫ h)
          (snd _ _ ≫ edgewiseSubdivision.toSelf K) ∧
        endIncl 0 _ ≫ H₀ = f ∧ endIncl 1 _ ≫ H₀ = edgewiseSubdivision.toSelf K ≫ s₀ := by
  let sdK := edgewiseSubdivision.obj K
  let W : Δ[1] ⊗ sdK ⟶ A ⊗ K :=
    lift (lift (snd _ _ ≫ leftEnds K) (fst _ _) ≫ h) (snd _ _ ≫ edgewiseSubdivision.toSelf K)
  have hW₀ : endIncl 0 sdK ≫ W = f ≫ q := by
    rw [hf]
    simp only [W, comp_lift, comp_lift_assoc, lift_snd_assoc, lift_fst, Category.id_comp]
    rw [show lift (leftEnds K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) =
      leftEnds K ≫ ι₀ from CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp),
      Category.assoc]
  have hW₁ : endIncl 1 sdK ≫ W = lift (SSet.const e) (edgewiseSubdivision.toSelf K) := by
    simp only [W, comp_lift, comp_lift_assoc, lift_snd_assoc, lift_fst, Category.id_comp]
    rw [show lift (leftEnds K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) =
      leftEnds K ≫ ι₁ from CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp),
      Category.assoc, he, comp_const]
  -- a lift of the cocone, and descent of its end
  obtain ⟨L₁, hL₁q, hL₁₀, -⟩ := exists_lift_of_start hq (⊥ : sdK.Subcomplex) W f
    (fromProdBot Δ[1] sdK E) hW₀.symm
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim))
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => x.2.elim))
  let g : K ⊗ Δ[0] ⟶ A ⊗ K := lift (SSet.const e) (fst K Δ[0])
  obtain ⟨s, H, hs, -, hH, hH₀, hH₁⟩ := exists_descent q
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex) g (fst sdK Δ[0] ≫ endIncl 1 sdK ≫ L₁)
    (fromProdBot K Δ[0] E) hq
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim))
    (by
      simp only [Category.assoc, hL₁q, hW₁, g, comp_lift, comp_const, whiskerRight_fst]
      rfl)
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim))
  let pt : ∀ X : SSet.{u}, X ⟶ X ⊗ Δ[0] := fun X =>
    lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X)
  let s₀ := pt K ≫ s
  let H' : Δ[1] ⊗ sdK ⟶ E :=
    lift (snd _ _) (lift (fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) ≫ H
  have hpt : ∀ ε : Fin 2, endIncl ε sdK ≫ H' = pt sdK ≫ sdK ◁ endIncl ε Δ[0] ≫ H := fun ε => by
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_
      (CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))) <;>
      simp [pt]
  have hH'₀ : endIncl 0 sdK ≫ H' = endIncl 1 sdK ≫ L₁ := by
    rw [hpt, hH₀, lift_fst_assoc, Category.id_comp]
  have hH'₁ : endIncl 1 sdK ≫ H' = edgewiseSubdivision.toSelf K ≫ s₀ := by
    rw [hpt, hH₁]
    simp only [s₀, pt, ← Category.assoc, lift_whiskerRight, comp_lift, Category.id_comp,
      Category.comp_id]
    exact congrArg (fun t => lift (edgewiseSubdivision.toSelf K) t ≫ s)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hs₀ : s₀ ≫ q = lift (SSet.const e) (𝟙 K) := by
    simp only [s₀, pt, Category.assoc, hs, g, comp_lift, comp_const, lift_fst]
  have hH' : H' ≫ q = snd _ _ ≫ lift (SSet.const e) (edgewiseSubdivision.toSelf K) := by
    simp only [H', Category.assoc, hH, g, comp_lift, comp_const, whiskerRight_fst,
      whiskerLeft_fst_assoc]
    exact congrArg (lift _) (lift_fst_assoc _ _ _)
  -- the square with sides the start, the lift and the homotopy
  obtain ⟨w, hw, -⟩ := endsUnion.exists_desc (⊥ : sdK.Subcomplex).ι
    ![curry (snd (Δ[1] : SSet.{u}) sdK ≫ f), curry H']
    (curry ((Δ[1] : SSet.{u}) ◁ fromProdBot Δ[1] sdK sdK ≫ snd (Δ[1] : SSet.{u}) sdK ≫ f))
    (fun ε => NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => x.2.elim))
  have hend : ∀ ε, endIncl 0 _ ≫ (Δ[1] : SSet.{u}) ◁ endsUnion.ofEnd _ ε ≫ uncurry w =
      endIncl ε sdK ≫ L₁ := fun ε => by
    rw [← uncurry_natural_left, hw]
    match ε with
    | 0 =>
      refine Eq.trans ?_ hL₁₀.symm
      change endIncl 0 _ ≫ uncurry (curry (snd (Δ[1] : SSet.{u}) sdK ≫ f)) = f
      rw [uncurry_curry, lift_snd_assoc, Category.id_comp]
    | 1 =>
      refine Eq.trans ?_ hH'₀
      change endIncl 0 _ ≫ uncurry (curry H') = _
      rw [uncurry_curry]
  obtain ⟨l, hlq, hl₀, hlS⟩ := exists_lift_of_start hq (endsUnion (⊥ : sdK.Subcomplex).ι)
    (snd _ _ ≫ W) L₁ (uncurry w) (by rw [hL₁q, lift_snd_assoc, Category.id_comp]) (by
      rw [← uncurry_natural_right, whiskerLeft_snd_assoc]
      refine curry_injective ?_
      rw [curry_uncurry]
      refine endsUnion.hom_ext _ (fun ε => ?_)
        (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim))
      rw [← Category.assoc, hw, ← curry_natural_left, whiskerLeft_snd_assoc,
        reassoc_of% (endsUnion.ofEnd_ι (⊥ : sdK.Subcomplex).ι ε)]
      match ε with
      | 0 =>
        change curry (snd (Δ[1] : SSet.{u}) sdK ≫ f) ≫ _ = _
        rw [← curry_natural_right, Category.assoc, hW₀]
      | 1 =>
        change curry H' ≫ _ = _
        rw [← curry_natural_right, hH', hW₁])
    (endsUnion.hom_ext _ (fun ε => by
        rw [← Category.assoc, endIncl_naturality, Category.assoc, hend, ← Category.assoc,
          endsUnion.ofEnd_ι])
      (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim)))
  have hfin : ∀ ε, endIncl ε sdK ≫ endIncl 1 _ ≫ l =
      endIncl 1 sdK ≫ uncurry (![curry (snd (Δ[1] : SSet.{u}) sdK ≫ f), curry H'] ε) := fun ε => by
    rw [← hw ε, uncurry_natural_left, ← hlS, endIncl_naturality_assoc,
      ← whiskerLeft_comp_assoc, endsUnion.ofEnd_ι]
  refine ⟨s₀, endIncl 1 _ ≫ l, hs₀, ?_, ?_, ?_⟩
  · rw [Category.assoc, hlq, lift_snd_assoc, Category.id_comp]
  · rw [hfin]
    change endIncl 1 sdK ≫ uncurry (curry (snd (Δ[1] : SSet.{u}) sdK ≫ f)) = f
    rw [uncurry_curry, lift_snd_assoc, Category.id_comp]
  · rw [hfin]
    change endIncl 1 sdK ≫ uncurry (curry H') = _
    rw [uncurry_curry, hH'₁]

/-- A section to which the lift of a colimit cocone of initial vertices descends is part of an
initial pairing. -/
theorem isInitialPairing_of_cocone (hq : leftFibrations q)
    (h : (reindexing SimplexCategory.rev).obj K ⊗ Δ[1] ⟶ A) (e : A _⦋0⦌)
    (hcol : IsColimitCocone h e) (f : edgewiseSubdivision.obj K ⟶ E)
    (hf : f ≫ q = lift (leftEnds K ≫ ι₀ ≫ h) (edgewiseSubdivision.toSelf K))
    (hinit : ∀ i, IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K) (f.app _ (pointInterval i)))
    {s₀ : K ⟶ E} {H₀ : Δ[1] ⊗ edgewiseSubdivision.obj K ⟶ E}
    (hs₀ : s₀ ≫ q = lift (SSet.const e) (𝟙 K))
    (hH₀q : H₀ ≫ q = lift (lift (snd _ _ ≫ leftEnds K) (fst _ _) ≫ h)
      (snd _ _ ≫ edgewiseSubdivision.toSelf K))
    (hH₀₀ : endIncl 0 _ ≫ H₀ = f)
    (hH₀₁ : endIncl 1 _ ≫ H₀ = edgewiseSubdivision.toSelf K ≫ s₀) :
    IsInitialPairing q e s₀ := by
  obtain ⟨he, hstrong⟩ := hcol
  refine ⟨hs₀, fun n a S hS ha hSv => ?_⟩
  let K' := (reindexing SimplexCategory.rev).obj K
  let sdK := edgewiseSubdivision.obj K
  let T₀ : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let v : (Δ[0] : SSet.{u}) ⟶ T₀ := SSet.yonedaEquiv.symm (boundaryVertex n 0)
  have : Mono v := mono_of_mono_fac
    (SSet.stdSimplex.isTerminalObj₀.hom_ext (v ≫ SSet.stdSimplex.isTerminalObj₀.from T₀) (𝟙 _))
  have hv : v = SSet.const (boundaryVertex n 0) := SSet.yonedaEquiv.injective (by
    rw [Equiv.apply_symm_apply, yonedaEquiv_const])
  -- the data on the ends and at the vertex
  let uA : Fin 2 → (T₀ ⟶ (ihom K').obj A) :=
    ![curry (fst K' T₀ ≫ ι₀ ≫ h), curry (snd K' T₀ ≫ a)]
  let uE : Fin 2 → (T₀ ⟶ (ihom sdK).obj E) :=
    ![curry (fst sdK T₀ ≫ f), curry (edgewiseSubdivision.toSelf K ▷ T₀ ≫ S)]
  obtain ⟨wA, hwA, hwAc⟩ := endsUnion.exists_desc v uA
    (curry (K' ◁ fst (Δ[1] : SSet.{u}) Δ[0] ≫ h)) (fun ε => by
      rw [← curry_natural_left]
      match ε with
      | 0 =>
        change _ = v ≫ curry (fst K' T₀ ≫ ι₀ ≫ h)
        rw [← curry_natural_left, whiskerLeft_fst_assoc, ← whiskerLeft_comp_assoc, lift_fst]
        refine congrArg curry ?_
        rw [← Category.assoc]
        exact congrArg (· ≫ h)
            (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
      | 1 =>
        change _ = v ≫ curry (snd K' T₀ ≫ a)
        rw [← curry_natural_left, whiskerLeft_snd_assoc, ← whiskerLeft_comp_assoc, lift_fst, hv,
          const_comp, ha, comp_const]
        refine congrArg curry ?_
        rw [show K' ◁ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) =
          fst K' Δ[0] ≫ ι₁ from NatTrans.ext (funext fun _ =>
              ConcreteCategory.hom_ext _ _ fun _ => rfl),
          Category.assoc, he, comp_const])
  obtain ⟨wE, hwE, hwEc⟩ := endsUnion.exists_desc v uE
    (curry (lift (snd sdK _ ≫ fst (Δ[1] : SSet.{u}) Δ[0]) (fst sdK _) ≫ H₀)) (fun ε => by
      rw [← curry_natural_left]
      have hε : sdK ◁ endIncl ε Δ[0] ≫ lift (snd sdK _ ≫ fst (Δ[1] : SSet.{u}) Δ[0]) (fst sdK _) =
          fst sdK Δ[0] ≫ endIncl ε sdK :=
        NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
      rw [reassoc_of% hε]
      match ε with
      | 0 =>
        change _ = v ≫ curry (fst sdK T₀ ≫ f)
        rw [← curry_natural_left, whiskerLeft_fst_assoc, hH₀₀]
      | 1 =>
        change _ = v ≫ curry (edgewiseSubdivision.toSelf K ▷ T₀ ≫ S)
        rw [← curry_natural_left, hH₀₁, whisker_exchange_assoc, hv, ← hSv]
        simp only [← Category.assoc]
        exact congrArg (fun t => curry (t ≫ S))
          (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))
  have hF₀ : uncurry wE ≫ q = intervalEnds (uncurry wA) (𝟙 K) := by
    rw [← uncurry_natural_right]
    refine curry_injective ?_
    rw [curry_uncurry]
    refine endsUnion.hom_ext _ (fun ε => ?_) ?_
    · rw [← Category.assoc, hwE, ← curry_natural_left]
      have hA : sdK ◁ endsUnion.ofEnd v ε ≫ leftEnds K ▷ _ ≫ uncurry wA =
          leftEnds K ▷ T₀ ≫ uncurry (uA ε) := by
        rw [whisker_exchange_assoc, ← uncurry_natural_left, hwA]
      rw [intervalEnds, comp_lift, hA, whiskerLeft_fst_assoc, Category.comp_id]
      match ε with
      | 0 =>
        change curry (fst sdK T₀ ≫ f) ≫ _ = curry (lift (_ ≫ uncurry (curry _)) _)
        rw [← curry_natural_right, Category.assoc, hf, uncurry_curry, comp_lift,
          whiskerRight_fst_assoc]
      | 1 =>
        change curry (edgewiseSubdivision.toSelf K ▷ T₀ ≫ S) ≫ _ =
          curry (lift (_ ≫ uncurry (curry _)) _)
        rw [← curry_natural_right, Category.assoc, hS, uncurry_curry, comp_lift,
          whiskerRight_snd_assoc, whiskerRight_fst, whiskerRight_snd_assoc]
    · rw [← Category.assoc, hwEc, ← curry_natural_left, ← curry_natural_right, Category.assoc,
        hH₀q, intervalEnds, comp_lift, comp_lift, whisker_exchange_assoc, ← uncurry_natural_left,
        hwAc, uncurry_curry, whiskerLeft_fst_assoc, Category.comp_id]
      refine congrArg curry (congrArg₂ lift ?_ ?_)
      · simp only [← Category.assoc]
        exact congrArg (· ≫ h)
            (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
      · exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  have hmem : ∀ z : (Δ[1] ⊗ T₀ : SSet.{u}) _⦋0⦌, z ∈ (endsUnion v).obj (op ⦋0⦌) := fun z => by
    obtain ⟨ε, t, rfl⟩ := exists_endIncl_eq z
    exact ((endsUnion.ofEnd v ε).app _ t).2
  obtain ⟨sec, hsec⟩ := intervalFamilies.exists_section_of_vertices hq hF₀ hmem fun i m z hz => by
    let t := T₀.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z.2
    refine Eq.mp (congrArg (IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K)) ?_) (hinit i)
    let it : (sdK ⊗ T₀) _⦋0⦌ := (pointInterval i, t)
    have key : sdK ◁ endsUnion.ofEnd v 0 ≫ uncurry wE = fst sdK T₀ ≫ f := by
      rw [← uncurry_natural_left, hwE]
      exact uncurry_curry _
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app key (op ⦋0⦌)) it).symm.trans ?_
    exact congrArg (fun w => (uncurry wE).app _ (pointInterval i, w))
      (Subtype.ext (first_eq_zero_of_notMem_endsUnion v z hz).symm)
  -- the cocones under the boundary
  let G := intervalFamilies.lowPart sec
  let F := intervalFamilies.intervalPart sec
  have hG : K' ◁ (endsUnion v).ι ≫ G = uncurry wA := by
    rw [intervalFamilies.lowPart_restrict, hsec, CategoryTheory.Functor.map_id, id_whiskerRight,
      Category.id_comp]
  have hF : sdK ◁ (endsUnion v).ι ≫ F = uncurry wE := by
    rw [intervalFamilies.intervalPart_restrict, hsec, CategoryTheory.Functor.map_id,
      id_whiskerRight, Category.id_comp]
  have hFq : F ≫ q = intervalEnds G (𝟙 K) := by
    rw [intervalFamilies.intervalPart_comp, hsec]
  have hGend : ∀ ε, K' ◁ endIncl ε T₀ ≫ G = uncurry (uA ε) := fun ε => by
    rw [← endsUnion.ofEnd_ι v ε, whiskerLeft_comp_assoc, hG, ← uncurry_natural_left, hwA]
  have hFend : ∀ ε, sdK ◁ endIncl ε T₀ ≫ F = uncurry (uE ε) := fun ε => by
    rw [← endsUnion.ofEnd_ι v ε, whiskerLeft_comp_assoc, hF, ← uncurry_natural_left, hwE]
  have hGv : K' ◁ ((Δ[1] : SSet.{u}) ◁ v) ≫ G = K' ◁ fst (Δ[1] : SSet.{u}) Δ[0] ≫ h := by
    rw [← endsUnion.ofCylinder_ι v, whiskerLeft_comp_assoc, hG, ← uncurry_natural_left, hwAc,
      uncurry_curry]
  let rot : ∀ X Y : SSet.{u}, (X ⊗ Y) ⊗ Δ[1] ⟶ X ⊗ (Δ[1] ⊗ Y) := fun X Y =>
    lift (fst _ _ ≫ fst X Y) (lift (snd _ _) (fst _ _ ≫ snd X Y))
  have hc₀ : ι₀ ≫ rot K' T₀ ≫ G = fst K' T₀ ≫ ι₀ ≫ h := by
    rw [show fst K' T₀ ≫ ι₀ ≫ h = uncurry (uA 0) from (uncurry_curry _).symm, ← hGend 0,
      ← Category.assoc]
    exact congrArg (· ≫ G)
        (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
  have hc₁ : ι₁ ≫ rot K' T₀ ≫ G = snd K' T₀ ≫ a := by
    rw [show snd K' T₀ ≫ a = uncurry (uA 1) from (uncurry_curry _).symm, ← hGend 1,
      ← Category.assoc]
    exact congrArg (· ≫ G)
        (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
  obtain ⟨τ, hτ⟩ := hstrong n (altSlice.lift (rot K' T₀ ≫ G) a hc₀ hc₁) (by
    refine altSlice.obj_ext ?_ ?_
    · change ((K' ◁ v) ▷ Δ[1]) ≫ rot K' T₀ ≫ G = (fst K' Δ[0] ▷ Δ[1]) ≫ h
      have e₁ : ((K' ◁ v) ▷ Δ[1]) ≫ rot K' T₀ = rot K' Δ[0] ≫ K' ◁ ((Δ[1] : SSet.{u}) ◁ v) :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp [rot])
          (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
      rw [reassoc_of% e₁, hGv, ← Category.assoc]
      exact congrArg (· ≫ h)
          (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
    · change v ≫ a = SSet.const e
      rw [hv, const_comp, ha])
  obtain ⟨G', b, hG'₀, hG'₁, rfl⟩ := altSlice.exists_lift_eq τ
  rw [altSlice.comp_lift] at hτ
  obtain ⟨hG'G, hb⟩ := altSlice.eq_of_lift_eq hτ
  -- the lift over the filler
  let T : SSet.{u} := Δ[n + 1]
  let Wb : Δ[1] ⊗ (sdK ⊗ T) ⟶ A ⊗ K :=
    lift (lift (lift (snd _ _ ≫ fst _ _ ≫ leftEnds K) (snd _ _ ≫ snd _ _)) (fst _ _) ≫ G')
      (snd _ _ ≫ fst _ _ ≫ edgewiseSubdivision.toSelf K)
  let bd : (sdK ⊗ T : SSet.{u}).Subcomplex :=
    Subcomplex.range (sdK ◁ ((∂Δ[n + 1] : Subcomplex.{u} _).ι : T₀ ⟶ T))
  have : Mono (sdK ◁ ((∂Δ[n + 1] : Subcomplex.{u} _).ι : T₀ ⟶ T)) :=
    (NatTrans.mono_iff_mono_app _).2 fun d =>
      (mono_iff_injective _).2 fun _ _ h' => Prod.ext (congrArg Prod.fst h' :)
        (Subtype.ext (congrArg Prod.snd h' :))
  let iso : sdK ⊗ T₀ ≅ (bd : SSet.{u}) := asIso (Subcomplex.toRange _)
  have hiso : iso.hom ≫ bd.ι = sdK ◁ (∂Δ[n + 1] : Subcomplex.{u} _).ι := Subcomplex.toRange_ι _
  let mid : Δ[1] ⊗ (sdK ⊗ T₀) ⟶ sdK ⊗ (Δ[1] ⊗ T₀) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  have hmid : (mid ≫ F) ≫ q = (Δ[1] : SSet.{u}) ◁ (iso.hom ≫ bd.ι) ≫ Wb := by
    rw [Category.assoc, hFq, hiso, intervalEnds, comp_lift, comp_lift]
    refine congrArg₂ lift ?_ ?_
    · rw [← Category.assoc mid, show mid ≫ leftEnds K ▷ _ =
        lift (lift (snd _ _ ≫ fst _ _ ≫ leftEnds K) (snd _ _ ≫ snd _ _)) (fst _ _) ≫ rot K' T₀ from
          NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl),
        Category.assoc, ← hG'G]
      simp only [← Category.assoc]
      exact congrArg (· ≫ G')
          (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
    · exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  have hinv : iso.inv ≫ sdK ◁ (∂Δ[n + 1] : Subcomplex.{u} _).ι = bd.ι := by
    rw [← hiso, Iso.inv_hom_id_assoc]
  have hstart : ∀ ε, endIncl ε (sdK ⊗ T₀) ≫ mid = sdK ◁ endIncl ε T₀ := fun _ =>
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  obtain ⟨L, hLq, hL₀, hLbd⟩ := exists_lift_of_start hq bd Wb (fst sdK T ≫ f)
    ((Δ[1] : SSet.{u}) ◁ iso.inv ≫ mid ≫ F) (by
      rw [Category.assoc, hf, comp_lift, comp_lift]
      refine congrArg₂ lift ?_
        (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
      rw [← Category.assoc (endIncl 0 _), show endIncl 0 (sdK ⊗ T) ≫
        lift (lift (snd _ _ ≫ fst _ _ ≫ leftEnds K) (snd _ _ ≫ snd _ _)) (fst _ _) =
          leftEnds K ▷ T ≫ ι₀ from
            NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl),
        Category.assoc, hG'₀, whiskerRight_fst_assoc]) (by
      rw [Category.assoc, hmid, ← whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc]) (by
      rw [← endIncl_naturality_assoc, reassoc_of% (hstart 0), hFend, ← hinv, Category.assoc]
      change iso.inv ≫ uncurry (curry (fst sdK T₀ ≫ f)) = _
      rw [uncurry_curry, whiskerLeft_fst_assoc])
  obtain ⟨s, -, hs, hsbd, -⟩ := exists_descent q (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
    (lift (snd K T ≫ b) (fst K T)) (endIncl 1 (sdK ⊗ T) ≫ L) S hq
    (by
      rw [hS, comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst, hb])
    (by
      rw [Category.assoc, hLq, comp_lift, comp_lift]
      refine congrArg₂ lift ?_
        (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
      rw [← Category.assoc (endIncl 1 _), show endIncl 1 (sdK ⊗ T) ≫
        lift (lift (snd _ _ ≫ fst _ _ ≫ leftEnds K) (snd _ _ ≫ snd _ _)) (fst _ _) =
          leftEnds K ▷ T ≫ ι₁ from
            NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl),
        Category.assoc, hG'₁, whiskerRight_snd_assoc, whiskerRight_snd_assoc])
    (by
      rw [← hiso, Category.assoc, endIncl_naturality_assoc, hLbd, ← endIncl_naturality_assoc,
        Iso.hom_inv_id_assoc, reassoc_of% (hstart 1), hFend]
      exact (uncurry_curry _).symm)
  exact ⟨b, s, hb, hsbd, hs⟩

/-- **A colimit of initial vertices gives an initial pairing.** -/
theorem exists_isInitialPairing (hq : leftFibrations q)
    (h : (reindexing SimplexCategory.rev).obj K ⊗ Δ[1] ⟶ A) (e : A _⦋0⦌)
    (hcol : IsColimitCocone h e) (f : edgewiseSubdivision.obj K ⟶ E)
    (hf : f ≫ q = lift (leftEnds K ≫ ι₀ ≫ h) (edgewiseSubdivision.toSelf K))
    (hinit : ∀ i, IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K) (f.app _ (pointInterval i))) :
    ∃ (s₀ : K ⟶ E) (H₀ : Δ[1] ⊗ edgewiseSubdivision.obj K ⟶ E),
      IsInitialPairing q e s₀ ∧
        H₀ ≫ q = lift (lift (snd _ _ ≫ leftEnds K) (fst _ _) ≫ h)
          (snd _ _ ≫ edgewiseSubdivision.toSelf K) ∧
        endIncl 0 _ ≫ H₀ = f ∧ endIncl 1 _ ≫ H₀ = edgewiseSubdivision.toSelf K ≫ s₀ := by
  obtain ⟨s₀, H₀, hs₀, hq₀, h₀, h₁⟩ := exists_pairing_of_cocone hq h e hcol.1 f hf
  exact ⟨s₀, H₀, isInitialPairing_of_cocone hq h e hcol f hf hinit hs₀ hq₀ h₀ h₁, hq₀, h₀, h₁⟩

end InfinityCat
