import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianLifts
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Sections
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Left modules are Cartesian fibred over algebras

For a left-tensored infinity-category the forgetful map `θ` from modules to algebras is an inner
fibration, the edges with invertible image among underlying objects are `θ`-Cartesian, and so `θ`
is a Cartesian fibration (Lurie, *Higher algebra*, Corollary 4.2.3.2).

A horn on such an edge is pulled to the interval times the simplex by the map that pinches the
last edge to its end.  At every entry `[n]` this gives vertical arrows with invertible marked
components at the last two vertices; these are final over their images, so the family extends,
and the simplex is the graph of the collapse onto the last edge.

## Main results

* `InfinityCat.innerFibration_leftModulesToAlgebras`
* `InfinityCat.IsLeftTensored.isCartesianEdge_of_isInvertibleEdge`: the criterion.
* `InfinityCat.IsLeftTensored.isCoCartesianFibration_op_leftModulesToAlgebras`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

namespace InfinityCat

namespace LeftModulesCartesian

open CartesianLifts (collapse lastEdge lastCollapse last_le_of_notMem_horn)

variable {n : ℕ}

/-- The pinch of the last edge to its end, from time `1` on. -/
def lastPinch (n : ℕ) : Fin 2 × Fin (n + 3) →o Fin (n + 3) where
  toFun x := if x.1 = 1 ∧ (Fin.last (n + 1)).castSucc ≤ x.2 then Fin.last (n + 2) else x.2
  monotone' x y h := by
    dsimp only
    split_ifs with hx hy hy
    · exact le_rfl
    · exact absurd ⟨le_antisymm (Fin.le_last _) (hx.1 ▸ h.1), hx.2.trans h.2⟩ hy
    · exact Fin.le_last _
    · exact h.2

/-- The graph of the collapse onto the last edge is fixed by the pinch. -/
theorem lift_collapse_lastPinch :
    lift (collapse.{u} n) (𝟙 _) ≫ mapOfPair (lastPinch n) = 𝟙 (Δ[n + 2] : SSet.{u}) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => asOrderHom_injective fun l =>
    ?_
  change lastPinch n (lastCollapse n (stdSimplex.asOrderHom x l), stdSimplex.asOrderHom x l) =
    stdSimplex.asOrderHom x l
  generalize stdSimplex.asOrderHom x l = v
  change (if (if v = Fin.last (n + 2) then (1 : Fin 2) else 0) = 1 ∧ _ then _ else v) = v
  by_cases hv : v = Fin.last (n + 2)
  · subst hv
    split_ifs <;> rfl
  · refine if_neg ?_
    rintro ⟨h, -⟩
    exact absurd ((if_neg hv).symm.trans h) (by decide)

/-- At time `0` the pinch fixes every vertex. -/
theorem lastPinch_zero (v : Fin (n + 3)) : lastPinch n (0, v) = v :=
  if_neg (c := (0 : Fin 2) = 1 ∧ (Fin.last (n + 1)).castSucc ≤ v) (t := Fin.last (n + 2)) fun h =>
    absurd h.1 (by decide)

/-- At time `1` the pinch carries the last edge to its end. -/
theorem lastPinch_one {v : Fin (n + 3)} (hv : (Fin.last (n + 1)).castSucc ≤ v) :
    lastPinch n (1, v) = Fin.last (n + 2) :=
  if_pos ⟨rfl, hv⟩

/-- The pinch starts at the identity. -/
theorem endIncl_zero_lastPinch :
    endIncl 0 Δ[n + 2] ≫ mapOfPair.{u} (lastPinch n) = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => asOrderHom_injective fun l =>
    ?_
  exact lastPinch_zero _

/-- The pinch leaves a vertex fixed or carries it to the end. -/
theorem lastPinch_cases (x : Fin 2 × Fin (n + 3)) :
    lastPinch n x = Fin.last (n + 2) ∨ lastPinch n x = x.2 :=
  ite_eq_or_eq _ _ _

/-- The pinch carries the horn into itself. -/
theorem range_lastPinch_le :
    Subcomplex.range ((Δ[1] : SSet.{u}) ◁ Λ[n + 2, Fin.last (n + 2)].ι ≫
      mapOfPair (lastPinch n)) ≤ Λ[n + 2, Fin.last (n + 2)] := by
  rintro d _ ⟨⟨t, ⟨a, ha⟩⟩, rfl⟩
  rw [mem_horn_iff] at ha ⊢
  refine fun h => ha (Set.eq_univ_of_forall fun v => ?_)
  rcases h.ge (Set.mem_univ v) with ⟨l, hl⟩ | hl
  · change lastPinch n (stdSimplex.asOrderHom t l, stdSimplex.asOrderHom a l) = v at hl
    rcases lastPinch_cases (stdSimplex.asOrderHom t l, stdSimplex.asOrderHom a l) with e | e
    · exact Or.inr (hl.symm.trans e)
    · exact Or.inl ⟨l, e.symm.trans hl⟩
  · exact Or.inr hl

/-- The pinched end lies in the horn. -/
theorem range_endIncl_one_lastPinch_le :
    Subcomplex.range (endIncl 1 Δ[n + 2] ≫ mapOfPair.{u} (lastPinch n)) ≤
      Λ[n + 2, Fin.last (n + 2)] := by
  rintro d _ ⟨a, rfl⟩
  rw [mem_horn_iff]
  intro h
  have hne : (Fin.last (n + 1)).castSucc ≠ Fin.last (n + 2) := (Fin.castSucc_lt_last _).ne
  rcases h.ge (Set.mem_univ (Fin.last (n + 1)).castSucc) with ⟨l, hl⟩ | hl
  · change (if (1 : Fin 2) = 1 ∧ (Fin.last (n + 1)).castSucc ≤ stdSimplex.asOrderHom a l then
      Fin.last (n + 2) else stdSimplex.asOrderHom a l) = _ at hl
    split_ifs at hl with hle
    · exact hne hl.symm
    · exact hle ⟨rfl, hl.ge⟩
  · exact hne hl

/-- A vertex of the last edge is carried along it or stays at the end. -/
theorem pinch_edge_cases {i : Fin (n + 3)} (hi : (Fin.last (n + 1)).castSucc ≤ i) :
    i = (Fin.last (n + 1)).castSucc ∨ i = Fin.last (n + 2) := by
  rcases (Fin.le_last i).eq_or_lt with h | h
  · exact Or.inr h
  · refine Or.inl (Fin.ext ?_)
    simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_last] at hi h ⊢
    omega

/-- Time and a pair, with the time next to the second entry. -/
noncomputable def spread (N U : SSet.{u}) : Δ[1] ⊗ (N ⊗ U) ⟶ N ⊗ (Δ[1] ⊗ U) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- The ends of the spread cylinder. -/
@[reassoc]
theorem endIncl_spread (i : Fin 2) (N U : SSet.{u}) :
    endIncl i (N ⊗ U) ≫ spread N U = N ◁ endIncl i U :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp [spread])
    (CartesianMonoidalCategory.hom_ext _ _ (by simp [spread, comp_const]) (by simp [spread]))

/-- The spread is natural in the second entry. -/
@[reassoc]
theorem whiskerLeft_spread (N : SSet.{u}) {U V : SSet.{u}} (g : U ⟶ V) :
    (Δ[1] : SSet.{u}) ◁ (N ◁ g) ≫ spread N V = spread N U ≫ N ◁ ((Δ[1] : SSet.{u}) ◁ g) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp [spread])
    (CartesianMonoidalCategory.hom_ext _ _ (by simp [spread]) (by simp [spread]))

/-- The spread keeps the first entry. -/
@[reassoc]
theorem spread_fst (N U : SSet.{u}) : spread N U ≫ fst _ _ = snd _ _ ≫ fst _ _ :=
  lift_fst _ _

/-- The cylinder of a spread family at a vertex of the first entry is the value there. -/
theorem cylinderEdge_spread {N U V X : SSet.{u}} (g : Δ[1] ⊗ U ⟶ V) (ψ : V ⟶ (ihom N).obj X)
    (k : N _⦋0⦌) (x : U _⦋0⦌) :
    cylinderEdge (spread N U ≫ N ◁ g ≫ uncurry ψ) ((k, x) : (N ⊗ U : SSet.{u}) _⦋0⦌) =
      (evalVertex X k).app _ (ψ.app _ (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ g))) := by
  have e : lift (𝟙 Δ[1]) (SSet.const ((k, x) : (N ⊗ U : SSet.{u}) _⦋0⦌)) ≫ spread N U =
      lift (SSet.const k) (lift (𝟙 Δ[1]) (SSet.const x)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [spread]
      exact const_comp (Y := N ⊗ U) (k, x) (fst N U)
    · simp [spread]
    · simp [spread]
      exact const_comp (Y := N ⊗ U) (k, x) (snd N U)
  change SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const ((k, x) : (N ⊗ U : SSet.{u}) _⦋0⦌)) ≫
    spread N U ≫ N ◁ g ≫ uncurry ψ) = _
  rw [reassoc_of% e, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc,
    lift_whiskerLeft_assoc]
  rw [← NatTrans.comp_app_apply, ← SSet.yonedaEquiv_comp, evalVertex]
  refine congrArg SSet.yonedaEquiv ?_
  simp only [← Category.assoc, comp_lift, comp_const, Category.comp_id]

end LeftModulesCartesian

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- A family of maps over algebras, with modules at every vertex, is a family of modules over
these algebras. -/
theorem exists_lift_leftModules {B : SSet.{u}} (C : B.Subcomplex)
    (hC : ∀ b : B _⦋0⦌, b ∈ C.obj (op ⦋0⦌)) (σ : (C : SSet.{u}) ⟶ (leftModules p r : SSet.{u}))
    (τ : B ⟶ algebraObjects p) (φ : B ⟶ (ihom (NDelta.{u} 1)).obj M)
    (hφ : C.ι ≫ φ = σ ≫ (leftModules p r).ι)
    (hφr : φ ≫ (ihom (NDelta.{u} 1)).map r = τ ≫ (DeltaAlg (𝟙 _) p).ι) :
    ∃ L : B ⟶ (leftModules p r : SSet.{u}), C.ι ≫ L = σ ∧ L ≫ leftModulesToAlgebras p r = τ := by
  have hrange : Subcomplex.range φ ≤ leftModules p r := by
    rintro d _ ⟨b, rfl⟩
    refine ⟨?_, fun v => ?_⟩
    · refine range_le_fibre _ _ _ ?_ d ⟨b, rfl⟩
      rw [Functor.map_comp, reassoc_of% hφr]
      refine (congrArg (τ ≫ ·) (?_ : (DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι ≫
        (ihom (NDelta.{u} 1)).map p = SSet.const _)).trans (comp_const _ _)
      refine ((congrArg (· ≫ _) (Subcomplex.homOfLE_ι
        (show DeltaAlg (𝟙 _) p ≤ sections p (𝟙 _) from inf_le_left))).symm.trans
          (Category.assoc _ _ _)).trans ?_
      rw [fibre_ι_comp, comp_const]
    · rw [← NatTrans.naturality_apply]
      have h : φ.app _ (B.map v.op b) = (σ.app _ ⟨B.map v.op b, hC _⟩).1 :=
        congrArg (fun ψ : (C : SSet.{u}) ⟶ _ => ψ.app _ ⟨B.map v.op b, hC _⟩) hφ
      rw [h]
      exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨B.map v.op b, hC _⟩).2.2
  refine ⟨Subcomplex.lift φ hrange, ?_, ?_⟩
  · rw [← cancel_mono (leftModules p r).ι, Category.assoc, Subcomplex.lift_ι, hφ]
  · rw [← cancel_mono (DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι, Category.assoc, leftModulesToAlgebras,
      Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, hφr]

/-- The forgetful map to algebras is an inner fibration. -/
theorem innerFibration_leftModulesToAlgebras [InnerFibration r] :
    InnerFibration (leftModulesToAlgebras p r) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  have : InnerFibration ((ihom (NDelta.{u} 1)).map r) := inferInstance
  obtain ⟨φ, hφ, hφr⟩ := exists_inner_horn_lift ((ihom (NDelta.{u} 1)).map r) h0 hn
    (σ ≫ (leftModules p r).ι) (τ ≫ (DeltaAlg (𝟙 _) p).ι) (by
      rw [Category.assoc, ← reassoc_of% sq.w, leftModulesToAlgebras, Subcomplex.lift_ι])
  obtain ⟨L, hL, hLθ⟩ := exists_lift_leftModules Λ[_, i]
    (fun b => by rw [horn_obj_eq_univ i 0]; exact Set.mem_univ _) σ τ φ hφ hφr
  exact ⟨⟨⟨L, hL, hLθ⟩⟩⟩

/-- An edge of modules with invertible image among underlying objects has invertible marked
components at every entry. -/
theorem IsLeftTensored.isInvertibleEdge_marked (hE : IsLeftTensored p r)
    {e : (leftModules p r : SSet.{u}) _⦋1⦌}
    (he : (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
      ((leftModulesUnderlyingMap p r).app _ e))
    {n : ℕ} {F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF : IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge n) F)
    (h : (evalVertex M (NDelta.pt fun _ : Fin 1 => ⦋n⦌)).app _ e.1 ∈
      (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌)).obj (op ⦋1⦌)) :
    (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge (F.app _ ⟨_, h⟩) := by
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have : InnerFibration π := hE.isCoCartesianFibration.1
  have hfib : ((ihom (NDelta.{u} 1)).map (r ≫ p)).app _ e.1 =
      ((ihom (NDelta.{u} 1)).obj (NDelta.{u} 1)).σ 0 (homVertexEquiv _ _ (𝟙 _)) := by
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.2.1
    rw [← hf, Subsingleton.elim f (SimplexCategory.σ 0)]
    rfl
  have hmod : ∀ i, IsLeftModule p r ((homVertexEquiv (NDelta.{u} 1) M).symm
      (((ihom (NDelta.{u} 1)).obj M).δ i e.1)) := fun i =>
    (vertex_mem_fullSubcomplex_iff _).1 ((leftModules p r : SSet.{u}).δ i e).2.2
  have key := IsAssociatedFunctor.isInvertibleEdge_map_evalAt (p := π) (P := (DeltaN.{u} 1)ᵒᵖ)
    (u := 𝟙 _) (Edge.mk' e.1) hfib (x := NDelta.pt fun _ => ⦋n⦌)
    (a := NDelta.pt fun _ => ⦋0⦌) (NDelta.lastVertexEdge n) (F := F) hF
    ((hmod 1).isCoCartesianEdge _ (isLastVertexEdge_lastVertexEdge n))
    ((hmod 0).isCoCartesianEdge _ (isLastVertexEdge_lastVertexEdge n))
    (LocalizationExistence.isInvertibleEdge_app (tensoredUnderlying p r).ι he)
    (Edge.mk' (X := (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u})) ⟨_, h⟩) rfl
  exact (isInvertibleEdge_iff_edge _).1 key

open LeftModulesCartesian CartesianLifts in
/-- **An edge of modules with invertible image among underlying objects is Cartesian over the
algebras.** -/
theorem IsLeftTensored.isCartesianEdge_of_isInvertibleEdge (hE : IsLeftTensored p r)
    {e : (leftModules p r : SSet.{u}) _⦋1⦌}
    (he : (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
      ((leftModulesUnderlyingMap p r).app _ e)) :
    SSet.IsCartesianEdge (leftModulesToAlgebras p r) e := by
  intro n σ τ hσe sq
  choose F hF hFe using hE.segal
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have : InnerFibration π := hE.isCoCartesianFibration.1
  have := hE.isIsofibration.1
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  let N : SSet.{u} := NDelta.{u} 1
  let Hn : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, Fin.last (n + 2)]
  let B : SSet.{u} := N ⊗ Δ[n + 2]
  let C : B.Subcomplex := Hn.preimage (snd N Δ[n + 2])
  let toHorn : (C : SSet.{u}) ⟶ N ⊗ (Hn : SSet.{u}) := lift (C.ι ≫ fst _ _)
    (Subcomplex.lift (C.ι ≫ snd _ _) (by rintro d _ ⟨x, rfl⟩; exact x.2))
  have htoHorn : toHorn ≫ N ◁ Hn.ι = C.ι := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
      exact Subcomplex.lift_ι _ _
  let G : N ⊗ (Hn : SSet.{u}) ⟶ M := uncurry (σ ≫ (leftModules p r).ι)
  let T : N ⊗ Δ[n + 2] ⟶ A := uncurry (τ ≫ (DeltaAlg (𝟙 _) p).ι)
  have hG : G ≫ r ≫ p = fst _ _ := uncurry_leftModules_comp σ
  have hT : T ≫ p = fst _ _ := uncurry_algebraObjects_comp τ
  have hGT : G ≫ r = N ◁ Hn.ι ≫ T := by
    rw [← MonoidalClosed.uncurry_natural_left, ← reassoc_of% sq.w,
      leftModulesToAlgebras, Subcomplex.lift_ι, ← MonoidalClosed.uncurry_natural_right,
      Category.assoc]
  let R : Δ[1] ⊗ Δ[n + 2] ⟶ (Δ[n + 2] : SSet.{u}) := mapOfPair (lastPinch n)
  let R' : Δ[1] ⊗ (Hn : SSet.{u}) ⟶ (Hn : SSet.{u}) :=
    Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ Hn.ι ≫ R) range_lastPinch_le
  let R₁ : Δ[n + 2] ⟶ (Hn : SSet.{u}) :=
    Subcomplex.lift (endIncl 1 Δ[n + 2] ≫ R) range_endIncl_one_lastPinch_le
  have hR' : R' ≫ Hn.ι = (Δ[1] : SSet.{u}) ◁ Hn.ι ≫ R := Subcomplex.lift_ι _ _
  have hR₁ : R₁ ≫ Hn.ι = endIncl 1 _ ≫ R := Subcomplex.lift_ι _ _
  have hR'₀ : endIncl 0 _ ≫ R' = 𝟙 (Hn : SSet.{u}) := by
    rw [← cancel_mono Hn.ι, Category.assoc, hR', ← endIncl_naturality_assoc]
    exact ((congrArg (Hn.ι ≫ ·) endIncl_zero_lastPinch).trans (Category.comp_id _)).trans
      (Category.id_comp _).symm
  have hR'₁ : endIncl 1 _ ≫ R' = Hn.ι ≫ R₁ := by
    rw [← cancel_mono Hn.ι, Category.assoc, hR', ← endIncl_naturality_assoc, Category.assoc, hR₁]
  -- the pinched cylinders
  obtain ⟨W, hW⟩ : ∃ W : Δ[1] ⊗ B ⟶ A, W = spread N _ ≫ N ◁ R ≫ T := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Δ[1] ⊗ (C : SSet.{u}) ⟶ M,
      H = (Δ[1] : SSet.{u}) ◁ toHorn ≫ spread N _ ≫ N ◁ R' ≫ G := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : B ⟶ M, y = N ◁ R₁ ≫ G := ⟨_, rfl⟩
  have hWp : W ≫ p = snd _ _ ≫ fst _ _ := by
    rw [hW, Category.assoc, Category.assoc, hT, whiskerLeft_fst, spread_fst]
  have hHp : H ≫ r ≫ p = snd _ _ ≫ toHorn ≫ fst _ _ := by
    rw [hH]
    simp only [Category.assoc]
    rw [hG, whiskerLeft_fst, spread_fst, whiskerLeft_snd_assoc]
  have hHr : H ≫ r = (Δ[1] : SSet.{u}) ◁ C.ι ≫ W := by
    rw [hH, hW]
    simp only [Category.assoc]
    rw [hGT, ← MonoidalCategory.whiskerLeft_comp_assoc N R', hR',
      MonoidalCategory.whiskerLeft_comp_assoc, ← whiskerLeft_spread_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, htoHorn]
  have hW₁ : endIncl 1 B ≫ W = y ≫ r := by
    rw [hW, hy, Category.assoc, hGT, endIncl_spread_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hR₁]
  have hH₁ : endIncl 1 _ ≫ H = C.ι ≫ y := by
    rw [hH, hy, ← endIncl_naturality_assoc, endIncl_spread_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hR'₁, MonoidalCategory.whiskerLeft_comp_assoc,
      reassoc_of% htoHorn]
  have hH₀ : endIncl 0 _ ≫ H = toHorn ≫ G := by
    rw [hH, ← endIncl_naturality_assoc, endIncl_spread_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hR'₀, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  obtain ⟨m₀, hm₀₀, hm₀₁, hm₀a⟩ := vertArrows.exists_lift (q := r ≫ p) (f₀ := 𝟙 M) (f₁ := 𝟙 M)
    (toHorn ≫ G) (C.ι ≫ y) H (hH₀.trans (Category.comp_id _).symm)
    (hH₁.trans (Category.comp_id _).symm) (by
      rw [hHp, Category.id_comp, Category.assoc, hG])
  obtain ⟨t, ht₀, ht₁, hta⟩ := vertArrows.exists_lift (q := p) (f₀ := 𝟙 A) (f₁ := r)
    (endIncl 0 B ≫ W) y W (Category.comp_id _).symm hW₁ (by
      rw [Category.id_comp, Category.assoc, hWp, lift_snd_assoc, Category.id_comp])
  have hmt : m₀ ≫ arrowImage p r = C.ι ≫ t := by
    refine vertArrows.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, arrowImage_π₀, reassoc_of% hm₀₀, Category.assoc, ht₀,
        endIncl_naturality_assoc, ← hHr, reassoc_of% hH₀]
    · rw [Category.assoc, arrowImage_π₁, hm₀₁, Category.assoc, ht₁]
    · rw [arrow_comp_arrowImage, hm₀a, vertArrows.arrow_comp, hta, hHr]
  have hC : ∀ b : B _⦋0⦌, b ∈ C.obj (op ⦋0⦌) := fun b => by
    change b.2 ∈ Hn.obj _
    rw [show Hn = Λ[n + 2, Fin.last (n + 2)] from rfl, horn_obj_eq_univ _ 0]
    exact Set.mem_univ _
  -- the arrows at the last two vertices are final
  have hfinal : ∀ b : B _⦋0⦌,
      ((Fin.last (n + 1)).castSucc : Fin (n + 3)) ≤ stdSimplex.asOrderHom b.2 0 →
      IsFinalOver (arrowImage p r) (m₀.app _ ⟨b, hC b⟩) := fun b hb => by
    obtain ⟨k, hk⟩ := NDelta.exists_pt_eq b.1
    let z := m₀.app _ (⟨b, hC b⟩ : (C : SSet.{u}) _⦋0⦌)
    have hzs : (r ≫ p).app _ ((vertArrows.π₀ (r ≫ p) (𝟙 M) (𝟙 M)).app _ z) =
        NDelta.pt fun _ => ⦋k⦌ := by
      refine Eq.trans ?_ hk.symm
      exact congrArg (fun φ => φ.app _ (⟨b, hC b⟩ : (C : SSet.{u}) _⦋0⦌))
        (show m₀ ≫ vertArrows.π₀ (r ≫ p) (𝟙 M) (𝟙 M) ≫ r ≫ p = C.ι ≫ fst _ _ by
          rw [reassoc_of% hm₀₀, hG, lift_fst])
    have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre π _
    refine isFinalOver_arrowImage hE.isIsofibration hE.isDeltaMonoidal.isCoCartesianFibration
      hE.isCoCartesianFibration hE.isCoCartesianEdge_map z hzs (hFe k) fun hmem => ?_
    let i : Fin (n + 3) := stdSimplex.asOrderHom b.2 0
    let h₀ : (Hn : SSet.{u}) _⦋0⦌ := ⟨b.2, hC b⟩
    let l : (Hn : SSet.{u}) _⦋1⦌ :=
      SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const h₀) ≫ R')
    have hl : l.1 0 = i ∧ l.1 1 = Fin.last (n + 2) := by
      refine ⟨?_, ?_⟩
      · exact lastPinch_zero _
      · exact lastPinch_one hb
    have hedge : vertArrowEdge p r z =
        (evalVertex M b.1).app _ (σ.app _ l).1 := by
      refine (vertArrowEdge_app p r m₀ (⟨b, hC b⟩ : (C : SSet.{u}) _⦋0⦌)).trans ?_
      rw [hm₀a, hH]
      refine (cylinderEdge_whiskerLeft _ _ _).trans ?_
      exact cylinderEdge_spread R' (σ ≫ (leftModules p r).ι) b.1 h₀
    have hinv : (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
        ((leftModulesUnderlyingMap p r).app _ (σ.app _ l)) := by
      rcases pinch_edge_cases hb with hi | hi
      · rwa [show l = horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
            (Fin.last (n + 2)) (Fin.le_last _) (by
              rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
              exact Finset.card_le_two.trans (by omega)) from
          Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by
            fin_cases j
            · exact hl.1.trans hi
            · exact hl.2), hσe]
      · have hdeg : l = (Hn : SSet.{u}).σ 0 ⟨b.2, hC b⟩ :=
          Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by
            fin_cases j
            · exact hl.1
            · exact hl.2.trans hi.symm)
        rw [hdeg]
        refine cast (congrArg (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
          ((σ_naturality_apply (leftModulesUnderlyingMap p r) 0 _).symm.trans
            (congrArg ((leftModulesUnderlyingMap p r).app _) (σ_naturality_apply σ 0 _).symm)))
          ((isInvertibleEdge_iff_edge (Edge.id _)).1 (isInvertibleEdge_id
            ((leftModulesUnderlyingMap p r).app _ (σ.app _ ⟨b.2, hC b⟩))))
    have hm : (evalVertex M (NDelta.pt fun _ : Fin 1 => ⦋k⦌)).app _ (σ.app _ l).1 ∈
        (fibre (r ≫ p) (NDelta.pt fun _ => ⦋k⦌)).obj (op ⦋1⦌) := by
      rw [show evalVertex M (NDelta.pt fun _ : Fin 1 => ⦋k⦌) = evalVertex M b.1 by rw [hk], ← hedge]
      exact hmem
    have h := hE.isInvertibleEdge_marked hinv (hF k) hm
    rwa [show (⟨vertArrowEdge p r z, hmem⟩ : (fibre (r ≫ p)
        (NDelta.pt fun _ => ⦋k⦌) : SSet.{u}) _⦋1⦌) = ⟨_, hm⟩ from
      Subtype.ext (hedge.trans (congrArg (fun v => (evalVertex M v).app _ (σ.app _ l).1) hk.symm))]
  obtain ⟨m, hmC, hmt'⟩ := IsFinalOver.exists_extension (π := arrowImage p r) C hC m₀ t hmt
    fun d b _ hbC => hfinal _ (by
      change _ ≤ stdSimplex.asOrderHom ((Δ[n + 2] : SSet.{u}).map _ b.2) 0
      exact last_le_of_notMem_horn b.2 hbC)
  let s : B ⟶ Δ[1] ⊗ B := lift (snd _ _ ≫ collapse n) (𝟙 _)
  have hsR : s ≫ spread N _ ≫ N ◁ R = 𝟙 B := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [s, spread, B]) ?_
    simp only [Category.assoc, whiskerLeft_snd, Category.id_comp]
    have e : s ≫ spread N _ ≫ snd _ _ = snd _ _ ≫ lift (collapse n) (𝟙 _) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [s, spread, B]) (by simp [s, spread, B])
    rw [reassoc_of% e, lift_collapse_lastPinch, Category.comp_id]
  have hsr : (s ≫ vertArrows.arrow m) ≫ r = T := by
    rw [Category.assoc, ← arrow_comp_arrowImage, hmt', hta]
    rw [hW, ← Category.assoc (spread N _), ← Category.assoc s, hsR, Category.id_comp]
  have : Mono (N ◁ Hn.ι) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (CategoryTheory.mono_iff_injective _).2 fun a b h =>
      Prod.ext (congrArg (fun q : (N ⊗ Δ[n + 2] : SSet.{u}).obj d => q.1) h :)
        (Subtype.ext (congrArg (fun q : (N ⊗ Δ[n + 2] : SSet.{u}).obj d => q.2) h :))
  have hsι : N ◁ Hn.ι ≫ s ≫ vertArrows.arrow m = G := by
    let j : N ⊗ (Hn : SSet.{u}) ⟶ (C : SSet.{u}) := Subcomplex.lift (N ◁ Hn.ι) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2.2)
    have hj : j ≫ C.ι = N ◁ Hn.ι := Subcomplex.lift_ι _ _
    have hjt : j ≫ toHorn = 𝟙 _ := by
      rw [← cancel_mono (N ◁ Hn.ι), Category.assoc, htoHorn, hj, Category.id_comp]
    have e : N ◁ Hn.ι ≫ s =
        lift (snd _ _ ≫ Hn.ι ≫ collapse n) j ≫ (Δ[1] : SSet.{u}) ◁ C.ι :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [s, B]) (by simp [s, B, hj])
    rw [reassoc_of% e, ← vertArrows.arrow_comp, hmC, hm₀a]
    rw [hH, lift_whiskerLeft_assoc, hjt]
    have e' : lift (snd N (Hn : SSet.{u}) ≫ Hn.ι ≫ collapse n) (𝟙 _) ≫
        spread N _ ≫ N ◁ R' = 𝟙 _ := by
      rw [← cancel_mono (N ◁ Hn.ι)]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hR', Category.id_comp]
      rw [MonoidalCategory.whiskerLeft_comp, ← whiskerLeft_spread_assoc]
      have : lift (snd N (Hn : SSet.{u}) ≫ Hn.ι ≫ collapse n) (𝟙 _) ≫
          (Δ[1] : SSet.{u}) ◁ (N ◁ Hn.ι) = N ◁ Hn.ι ≫ s :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp [s, B]) (by simp [s, B])
      rw [reassoc_of% this, hsR, Category.comp_id]
    rw [reassoc_of% e']
  obtain ⟨L, hL, hLθ⟩ := exists_lift_leftModules Hn
    (fun b => by rw [show Hn = Λ[n + 2, Fin.last (n + 2)] from rfl, horn_obj_eq_univ _ 0]
                 exact Set.mem_univ _)
    σ τ (curry (s ≫ vertArrows.arrow m))
    (by
      refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, hsι])
    (by
      refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hsr])
  exact ⟨⟨⟨L, hL, hLθ⟩⟩⟩

/-- **Left modules are Cartesian fibred over algebras.** -/
theorem IsLeftTensored.isCoCartesianFibration_op_leftModulesToAlgebras
    (hE : IsLeftTensored p r) :
    IsCoCartesianFibration (opFunctor.map (leftModulesToAlgebras p r)) := by
  have := hE.isIsofibration.1
  have : InnerFibration r := hE.isIsofibration.2.2.1
  have := innerFibration_leftModulesToAlgebras (p := p) (r := r)
  refine ⟨SSet.JoyalHorn.innerFibration_op, fun z g hg => ?_⟩
  obtain ⟨z, rfl⟩ := opObjEquiv.symm.surjective z
  obtain ⟨g, rfl⟩ := opObjEquiv.symm.surjective g
  have hz : (algebraObjects p : SSet.{u}).δ 0 g = (leftModulesToAlgebras p r).app _ z := by
    have h := congrArg opObjEquiv hg
    rw [op_δ] at h
    simp only [Equiv.apply_symm_apply] at h
    exact h
  obtain ⟨h, hθ, h₁, hi⟩ := hE.exists_transformation_over (L := Δ[0]) (SSet.const z)
    (snd _ _ ≫ SSet.yonedaEquiv.symm g) (by
      rw [ι₁_snd_assoc, const_comp, const_comp, yonedaEquiv_symm_app_one, hz])
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let e := SSet.yonedaEquiv (lift (SSet.const o) (𝟙 Δ[1]) ≫ h)
  have he₀ : (leftModules p r : SSet.{u}).δ 0 e = z := by
    rw [δ_zero_yonedaEquiv, NatTrans.comp_app_apply]
    refine Eq.trans ?_ ((congrArg (fun φ => φ.app _ o) h₁).trans (SSet.const_app_vertex _ _))
    exact congrArg (h.app _) (Prod.ext (stdSimplex.obj₀Equiv.injective
      (Subsingleton.elim (α := Fin 1) _ _)) rfl)
  have heθ : (leftModulesToAlgebras p r).app _ e = g := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hθ, ← Category.assoc, lift_snd,
      Category.id_comp, Equiv.apply_symm_apply]
  refine ⟨opObjEquiv.symm e, ?_, congrArg opObjEquiv.symm heθ,
    isCoCartesianEdge_op_of_isCartesianEdge (hE.isCartesianEdge_of_isInvertibleEdge ?_)⟩
  · rw [op_δ]
    exact congrArg opObjEquiv.symm he₀
  · let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
    have : InnerFibration π := hE.isCoCartesianFibration.1
    have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre π _
    have := (isInvertibleEdge_iff_edge _).1 (hi o)
    rwa [← Category.assoc, SSet.yonedaEquiv_comp] at this

end InfinityCat
