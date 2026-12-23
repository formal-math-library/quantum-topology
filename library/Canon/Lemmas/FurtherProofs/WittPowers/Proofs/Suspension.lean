import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.InfinityCat.SimplexContractions
import Canon.Lemmas.FurtherProofs.Hurewicz.Surjectivity
import Canon.Lemmas.FurtherProofs.WittPowers.Basic

/-!
# Suspension of homology classes of loops

A family of loops sweeps out simplices of one dimension more.  On a space with trivial homotopy up
to dimension `m` this makes every homology class of degree `m + 1` from a class of loops of degree
`m`, so that divisibility passes from the homology of the loops to the homology of the space.

## Main results

* `FurtherProofs.WittPowers.exists_nsmul_homologyι_eq`: a homotopy of a chain map with itself
  carries cycles to multiples of homology classes, if the homology of the source is divisible.
* `FurtherProofs.WittPowers.divisible_homology_succ_of_loops`: divisibility of the homology of
  the loops gives divisibility of the homology of the component, one degree higher.
-/

open CategoryTheory CoherentPoint HigherCat Limits Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace FurtherProofs.WittPowers

/-! ### Homotopies of a chain map with itself -/

/-- Let the homology of `C` be divisible.  A homotopy of a chain map `C ⟶ D` with itself carries
cycles to multiples of homology classes of `D`. -/
theorem exists_nsmul_homologyι_eq {C D : ChainComplex AddCommGrpCat.{0} ℕ} {φ : C ⟶ D}
    (h : Homotopy φ φ) {n : ℕ} (hC : Divisible (C.homology (n + 1))) {c : C.X (n + 1)}
    (hc : C.d (n + 1) n c = 0) {N : ℕ} (hN : N ≠ 0) :
    ∃ a : D.homology (n + 2), N • D.homologyι (n + 2) a =
      D.pOpcycles (n + 2) (h.hom (n + 1) (n + 2) c) := by
  have hcomm : ∀ (k : ℕ) (x : C.X (k + 1)), h.hom k (k + 1) (C.d (k + 1) k x) +
      D.d (k + 2) (k + 1) (h.hom (k + 1) (k + 2) x) = 0 := by
    intro k x
    have h1 := h.comm (k + 1)
    rw [dNext_eq (i' := k) (w := by simp), prevD_eq (j' := k + 2) (w := by simp)] at h1
    exact ConcreteCategory.congr_hom (right_eq_add.1 h1) x
  have hex : ∀ {A : ChainComplex AddCommGrpCat.{0} ℕ} {k : ℕ} (x : A.X (k + 1)),
      A.d (k + 1) k x = 0 → ∃ b, A.homologyι (k + 1) b = A.pOpcycles (k + 1) x :=
    fun {A k} x hx => (ShortComplex.ab_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk _ _ (A.homologyι_comp_fromOpcycles (k + 1) k))
      (A.homologyIsKernel (k + 1) k (by simp))) _
      ((ConcreteCategory.congr_hom (A.p_fromOpcycles (k + 1) k) x).trans hx)
  obtain ⟨b, hb⟩ := hex c hc
  obtain ⟨b', rfl⟩ := hC N hN b
  obtain ⟨c', hc'⟩ := (AddCommGrpCat.epi_iff_surjective (C.pOpcycles (n + 1))).1 inferInstance
    (C.homologyι (n + 1) b')
  have hdc' : C.d (n + 1) n c' = 0 := by
    rw [← show C.fromOpcycles (n + 1) n (C.pOpcycles (n + 1) c') = C.d (n + 1) n c' from
      ConcreteCategory.congr_hom (C.p_fromOpcycles (n + 1) n) c', hc']
    exact ConcreteCategory.congr_hom (C.homologyι_comp_fromOpcycles (n + 1) n) b'
  obtain ⟨w, hw⟩ : ∃ w, C.d (n + 2) (n + 1) w = c - N • c' := by
    refine (ShortComplex.ab_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk _ _ (C.d_pOpcycles (n + 2) (n + 1)))
      (C.opcyclesIsCokernel (n + 2) (n + 1) (by simp))) (c - N • c') ?_
    change C.pOpcycles (n + 1) (c - N • c') = 0
    rw [map_sub, map_nsmul, hc', ← hb, map_nsmul, sub_self]
  obtain ⟨a, ha⟩ := hex (h.hom (n + 1) (n + 2) c') (by
    have h1 := hcomm n c'
    rwa [hdc', map_zero, zero_add] at h1)
  refine ⟨a, ?_⟩
  have h1 := eq_neg_of_add_eq_zero_left (hcomm (n + 1) w)
  rw [hw, map_sub, sub_eq_iff_eq_add, ← map_neg] at h1
  rw [h1, map_add, ha, map_nsmul, map_nsmul]
  exact (add_eq_right.2 (ConcreteCategory.congr_hom (D.d_pOpcycles (n + 3) (n + 2)) _)).symm

/-- The value of the chain homotopy of a homotopy on the class of a simplex. -/
theorem pOpcycles_hom {X Y : SSet.{0}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) {m : ℕ}
    (u : X _⦋m⦌) :
    (Y.chainComplex (AddCommGrpCat.of ℤ)).pOpcycles (m + 1)
      ((H.chainComplexMap (AddCommGrpCat.of ℤ)).hom m (m + 1)
        (X.ιChainComplex (R := AddCommGrpCat.of ℤ) u (1 : ℤ))) =
      -∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) •
        simplexClass (H.toSimplicialObjectHomotopy.h k u) := by
  have h1 : (H.chainComplexMap (AddCommGrpCat.of ℤ)).hom m (m + 1) =
      -∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) •
        (sigmaConst.obj (AddCommGrpCat.of ℤ)).map (H.toSimplicialObjectHomotopy.h k) :=
    SimplicialObject.Homotopy.ToChainHomotopy.hom_eq _ _
  have h2 : X.ιChainComplex u ≫ (H.chainComplexMap (AddCommGrpCat.of ℤ)).hom m (m + 1) =
      -∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) •
        Y.ιChainComplex (H.toSimplicialObjectHomotopy.h k u) := by
    rw [h1]
    refine (Preadditive.comp_neg _ _).trans (congrArg _ ((Preadditive.comp_sum _ _ _).trans ?_))
    refine Finset.sum_congr rfl fun k _ => (Preadditive.comp_zsmul _ _ _).trans (congrArg _ ?_)
    exact (Sigma.ι_desc _ u).trans (Category.id_comp _)
  refine (congrArg _ (ConcreteCategory.congr_hom h2 (1 : ℤ))).trans ?_
  refine (map_neg ((Y.chainComplex (AddCommGrpCat.of ℤ)).pOpcycles (m + 1)).hom _).trans
    (congrArg _ ?_)
  refine (congrArg _ (sum_zsmul_apply _ _ _ _)).trans ((map_sum _ _ _).trans ?_)
  exact Finset.sum_congr rfl fun k _ => map_zsmul _ _ _

/-! ### The homotopy of the loops -/

/-- The vertices of a cylinder that is constant at both ends. -/
theorem app_vertex_of_ends {X Y : SSet.{0}} {h : X ⊗ Δ[1] ⟶ Y} {y : Y _⦋0⦌}
    (h₀ : SSet.ι₀ ≫ h = SSet.const y) (h₁ : SSet.ι₁ ≫ h = SSet.const y)
    (w : (X ⊗ Δ[1] : SSet.{0}) _⦋0⦌) : h.app (op ⦋0⦌) w = y := by
  obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective w.2
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  · rw [show w = SSet.ι₀.app (op ⦋0⦌) w.1 from
      Prod.ext rfl (hi.symm.trans (const_app_vertex _ _).symm)]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) w.1).trans
      (const_app_vertex _ _)
  · rw [show w = SSet.ι₁.app (op ⦋0⦌) w.1 from
      Prod.ext rfl (hi.symm.trans (const_app_vertex _ _).symm)]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) w.1).trans
      (const_app_vertex _ _)

variable {K : SSet.{0}} (x : K _⦋0⦌)

/-- The evaluation of loops. -/
def loopsEval : loops K x ⊗ Δ[1] ⟶ K :=
  (β_ _ _).hom ≫ MonoidalClosed.uncurry (hoPullback.path _ _)

theorem ι₀_loopsEval : SSet.ι₀ ≫ loopsEval x = SSet.const x := by
  have h : SSet.ι₀ ≫ (β_ (loops K x) Δ[1]).hom = pathSpace.incl (loops K x) 0 := by
    ext : 1 <;> simp [pathSpace.incl, SSet.ι₀]
  rw [loopsEval, reassoc_of% h, ← pathSpace.comp_ev, ← hoPullback.condition₀, SSet.comp_const]

theorem ι₁_loopsEval : SSet.ι₁ ≫ loopsEval x = SSet.const x := by
  have h : SSet.ι₁ ≫ (β_ (loops K x) Δ[1]).hom = pathSpace.incl (loops K x) 1 := by
    ext : 1 <;> simp [pathSpace.incl, SSet.ι₁]
  rw [loopsEval, reassoc_of% h, ← pathSpace.comp_ev, ← hoPullback.condition₁, SSet.comp_const]

theorem range_loopsEval_le :
    SSet.Subcomplex.range (loopsEval x) ≤ componentsSubcomplex K {SSet.π₀.mk x} := by
  rintro ⟨L⟩ _ ⟨q, rfl⟩
  refine mem_componentsSubcomplex_of_vertex (L := L) 0 (Set.mem_singleton_iff.2 ?_)
  have hv : vertex ((loopsEval x).app (op L) q) 0 = (loopsEval x).app (op ⦋0⦌) (vertex q 0) :=
    (NatTrans.naturality_apply (loopsEval x) _ q).symm
  exact congrArg SSet.π₀.mk
    (hv.trans (app_vertex_of_ends (ι₀_loopsEval x) (ι₁_loopsEval x) _))

/-- The evaluation of loops, as a homotopy of a constant map with itself. -/
def loopsHomotopy : SSet.Homotopy (SSet.const (basePoint K x) : loops K x ⟶ component K x)
    (SSet.const (basePoint K x)) where
  h := SSet.Subcomplex.lift (loopsEval x) (range_loopsEval_le x)
  h₀ := by
    rw [← cancel_mono (componentsSubcomplex K {SSet.π₀.mk x}).ι, Category.assoc,
      SSet.Subcomplex.lift_ι, ι₀_loopsEval]
    exact (SSet.const_comp (basePoint K x) (componentsSubcomplex K {SSet.π₀.mk x}).ι).symm
  h₁ := by
    rw [← cancel_mono (componentsSubcomplex K {SSet.π₀.mk x}).ι, Category.assoc,
      SSet.Subcomplex.lift_ι, ι₁_loopsEval]
    exact (SSet.const_comp (basePoint K x) (componentsSubcomplex K {SSet.π₀.mk x}).ι).symm
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-! ### Simplices as simplices of loops -/

/-- The collapse of a prism onto the cone over its second end. -/
def prismCone (m : ℕ) : Δ[1] ⊗ Δ[m] ⟶ (Δ[m + 1] : SSet.{0}) :=
  (Δ[1] ◁ SSet.stdSimplex.δ 0) ≫ InfinityCat.fromFirstVertex (m + 1)

theorem incl_zero_prismCone (m : ℕ) : pathSpace.incl Δ[m] 0 ≫ prismCone m =
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  ext d b
  exact SSet.stdSimplex.ext _ _ fun _ => rfl

theorem incl_one_prismCone (m : ℕ) :
    pathSpace.incl Δ[m] 1 ≫ prismCone m = SSet.stdSimplex.δ 0 := by
  ext d b
  exact SSet.stdSimplex.ext _ _ fun _ => rfl

theorem prismCone_apply {m d : ℕ} (s : (Δ[1] : SSet.{0}) _⦋d⦌) (t : (Δ[m] : SSet.{0}) _⦋d⦌)
    (l : Fin (d + 1)) : ((prismCone m).app _ (s, t) : (Δ[m + 1] : SSet.{0}) _⦋d⦌) l =
      if s l = 0 then 0 else (t l).succ := rfl

/-- The values of the collapse on the simplices of the prism. -/
theorem prismCone_objMk₁ {m : ℕ} (k : Fin (m + 1)) (l : Fin (m + 2)) :
    ((prismCone m).app _ (SSet.stdSimplex.objMk₁ k.succ.castSucc,
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ k)) : (Δ[m + 1] : SSet.{0}) _⦋m + 1⦌) l =
      if l ≤ k.castSucc then 0 else l := by
  rw [prismCone_apply]
  by_cases h : l ≤ k.castSucc
  · rw [if_pos h, if_pos]
    exact SSet.stdSimplex.objMk₁_of_castSucc_lt _ _
      (by simpa [Fin.lt_def, Fin.le_def, Nat.lt_succ_iff] using h)
  · rw [if_neg h, if_neg]
    · change (k.predAbove l).succ = l
      rw [Fin.predAbove_of_castSucc_lt _ _ (not_le.1 h), Fin.succ_pred]
    · rw [show (SSet.stdSimplex.objMk₁ k.succ.castSucc : (Δ[1] : SSet.{0}) _⦋m + 1⦌) l = 1 from
        SSet.stdSimplex.objMk₁_of_le_castSucc _ _
          (by simpa [Fin.lt_def, Fin.le_def, Nat.succ_le_iff] using h)]
      decide

/-- Two maps on a simplex that agree on a face agree on the simplices that miss its vertex. -/
theorem app_eq_of_ne {m d : ℕ} {X : SSet.{0}} {φ φ' : Δ[m + 1] ⟶ X} {i : Fin (m + 2)}
    (h : SSet.stdSimplex.δ i ≫ φ = SSet.stdSimplex.δ i ≫ φ') {s : (Δ[m + 1] : SSet.{0}) _⦋d⦌}
    (hs : ∀ l : Fin (d + 1), s l ≠ i) : φ.app (op ⦋d⦌) s = φ'.app (op ⦋d⦌) s := by
  obtain ⟨s, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
  obtain ⟨θ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' s i hs
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋d⦌)) (SSet.stdSimplex.objEquiv.symm θ)

/-- A simplex of a component that is constant at its first vertex and at the opposite face. -/
structure IsLoopSimplex {m : ℕ} (φ : Δ[m + 1] ⟶ component K x) : Prop where
  app_zero : φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = basePoint K x
  δ_zero : SSet.stdSimplex.δ 0 ≫ φ = SSet.const (basePoint K x)

variable {x}

namespace IsLoopSimplex

variable {m : ℕ} {φ φ' : Δ[m + 1] ⟶ component K x} (h : IsLoopSimplex x φ) (h' : IsLoopSimplex x φ')

/-- The segments from the first vertex to the opposite face, as a simplex of loops. -/
def toLoops : Δ[m] ⟶ loops K x :=
  hoPullback.mk (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    (MonoidalClosed.curry (prismCone m ≫ φ ≫ (componentsSubcomplex K {SSet.π₀.mk x}).ι))
    (by
      rw [SSet.const_comp, const_app_vertex, pathSpace.comp_ev, MonoidalClosed.uncurry_curry,
        ← Category.assoc, incl_zero_prismCone, SSet.const_comp]
      exact congrArg SSet.const (congrArg Subtype.val h.app_zero.symm))
    (by
      rw [SSet.const_comp, const_app_vertex, pathSpace.comp_ev, MonoidalClosed.uncurry_curry,
        ← Category.assoc, incl_one_prismCone, ← Category.assoc, h.δ_zero]
      exact (SSet.const_comp (basePoint K x) (componentsSubcomplex K {SSet.π₀.mk x}).ι).symm)

theorem homotopy_h (k : Fin (m + 1)) :
    (loopsHomotopy x).toSimplicialObjectHomotopy.h k (SSet.yonedaEquiv h.toLoops) =
      φ.app _ ((prismCone m).app _ (SSet.stdSimplex.objMk₁ k.succ.castSucc,
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ k))) := by
  have h1 : h.toLoops ▷ Δ[1] ≫ loopsEval x =
      (β_ _ _).hom ≫ prismCone m ≫ φ ≫ (componentsSubcomplex K {SSet.π₀.mk x}).ι := by
    rw [loopsEval, BraidedCategory.braiding_naturality_left_assoc,
      ← MonoidalClosed.uncurry_natural_left, toLoops, hoPullback.mk_path,
      MonoidalClosed.uncurry_curry]
  rw [← Equiv.symm_apply_apply SSet.yonedaEquiv h.toLoops] at h1
  refine Subtype.ext ?_
  change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv h.toLoops) ▷ Δ[1] ≫ loopsEval x).app _
    (SSet.prodStdSimplex.nonDegenerateEquiv₁ k).1 = _
  exact congrArg (fun f : Δ[m] ⊗ Δ[1] ⟶ K => f.app (op ⦋m + 1⦌)
    (SSet.prodStdSimplex.nonDegenerateEquiv₁ k).1) h1

/-- The first simplex swept out by the simplex of loops is the given one. -/
theorem homotopy_h_zero :
    (loopsHomotopy x).toSimplicialObjectHomotopy.h 0 (SSet.yonedaEquiv h.toLoops) =
      SSet.yonedaEquiv φ := by
  rw [homotopy_h]
  refine congrArg (φ.app (op ⦋m + 1⦌)) (SSet.stdSimplex.ext _ _ fun l => ?_)
  rw [prismCone_objMk₁]
  split_ifs with h
  · exact (le_antisymm h (Fin.zero_le _)).symm
  · rfl

/-- The other simplices swept out by the simplex of loops only depend on a face. -/
theorem homotopy_h_congr (hφ : SSet.stdSimplex.δ 1 ≫ φ = SSet.stdSimplex.δ 1 ≫ φ')
    {k : Fin (m + 1)} (hk : k ≠ 0) :
    (loopsHomotopy x).toSimplicialObjectHomotopy.h k (SSet.yonedaEquiv h.toLoops) =
      (loopsHomotopy x).toSimplicialObjectHomotopy.h k (SSet.yonedaEquiv h'.toLoops) := by
  rw [homotopy_h, homotopy_h]
  refine app_eq_of_ne hφ fun l => ?_
  rw [prismCone_objMk₁]
  split_ifs with hl
  · exact (Fin.succ_ne_zero 0).symm
  · rintro rfl
    exact hl (Fin.le_def.2 (by simpa using Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hk)))

/-- The faces of the simplex of loops are determined by the faces of the simplex. -/
theorem δ_toLoops {φ φ' : Δ[m + 2] ⟶ component K x} (h : IsLoopSimplex x φ)
    (h' : IsLoopSimplex x φ') {i : Fin (m + 2)}
    (hφ : SSet.stdSimplex.δ i.succ ≫ φ = SSet.stdSimplex.δ i.succ ≫ φ') :
    SSet.stdSimplex.δ i ≫ h.toLoops = SSet.stdSimplex.δ i ≫ h'.toLoops := by
  have h2 : (Δ[1] ◁ SSet.stdSimplex.δ i) ≫ prismCone (m + 1) ≫ φ =
      (Δ[1] ◁ SSet.stdSimplex.δ i) ≫ prismCone (m + 1) ≫ φ' := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_)
    obtain ⟨⟨d⟩⟩ := d
    refine app_eq_of_ne hφ (s := (prismCone (m + 1)).app (op ⦋d⦌)
      (q.1, (SSet.stdSimplex.δ i).app (op ⦋d⦌) q.2)) fun l => ?_
    rw [prismCone_apply]
    split_ifs with hl
    · exact (Fin.succ_ne_zero i).symm
    · exact fun he => Fin.succAbove_ne i _ (Fin.succ_injective _ he)
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp only [toLoops, Category.assoc, hoPullback.mk_fst]
  · simp only [toLoops, Category.assoc, hoPullback.mk_snd]
  · simp only [toLoops, Category.assoc, hoPullback.mk_path]
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left, reassoc_of% h2]

end IsLoopSimplex

/-! ### Divisible homology -/

/-- **Suspension.**  On a component with trivial homotopy groups up to dimension `m` the homology in
degree `m + 1` is divisible if the homology of the loops in degree `m` is. -/
theorem divisible_homology_succ_of_loops [SSet.KanComplex K] (x : K _⦋0⦌) {m : ℕ} (hm : 1 ≤ m)
    (hK : ∀ j ≤ m + 1, Fills (component K x) j)
    (h : Divisible ((homology m).obj (loops K x))) :
    Divisible ((homology (m + 1)).obj (component K x)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have := kanComplex_componentsSubcomplex {SSet.π₀.mk x}
  suffices H : Divisible ((component K x).homology (AddCommGrpCat.of ℤ) (m + 2)) from H
  intro N hN a
  let φ₀ : Δ[m + 2] ⟶ component K x := SSet.const (basePoint K x)
  obtain ⟨y, hy, hya⟩ := exists_simplex_add hK (SSet.yonedaEquiv φ₀) a
  obtain ⟨φ, rfl⟩ := SSet.yonedaEquiv.surjective y
  have hφ : ∀ i, SSet.stdSimplex.δ i ≫ φ = SSet.stdSimplex.δ i ≫ φ₀ := fun i => by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact hy i
  have h₀ : IsLoopSimplex x φ₀ := ⟨const_app_vertex _ _, SSet.comp_const _ _⟩
  have h₁ : IsLoopSimplex x φ := ⟨(app_eq_of_ne (hφ 1) fun l => (Fin.succ_ne_zero 0).symm).trans
    h₀.app_zero, (hφ 0).trans h₀.δ_zero⟩
  let R := AddCommGrpCat.of ℤ
  obtain ⟨b, hb⟩ := exists_nsmul_homologyι_eq ((loopsHomotopy x).chainComplexMap R) h
    (c := (loops K x).ιChainComplex (R := R) (SSet.yonedaEquiv h₁.toLoops) (1 : ℤ) -
      (loops K x).ιChainComplex (R := R) (SSet.yonedaEquiv h₀.toLoops) (1 : ℤ))
    (by
      rw [map_sub, d_ιChainComplex, d_ιChainComplex, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        h₁.δ_toLoops h₀ (hφ i.succ)]) hN
  refine ⟨-b, homologyι_injective ?_⟩
  rw [map_nsmul, map_neg, smul_neg, hb, map_sub, map_sub, pOpcycles_hom, pOpcycles_hom, neg_sub_neg,
    neg_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single 0, h₁.homotopy_h_zero,
    h₀.homotopy_h_zero, hya]
  · simp
  · intro k _ hk
    rw [h₁.homotopy_h_congr h₀ (hφ 1) hk, sub_self]
  · exact fun h => absurd (Finset.mem_univ _) h

end FurtherProofs.WittPowers

end
