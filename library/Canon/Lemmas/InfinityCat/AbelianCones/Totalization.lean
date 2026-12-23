import Canon.Lemmas.InfinityCat.AbelianCones.Contraction

/-!
# The homology of cones on the simplices

Let `V` be a complex of coherent diagrams of simplicial abelian groups on the simplices with
fillable values, and suppose that in every degree the alternating complex of the homology groups
of the vertices of the values at `⦋0⦌, ⦋1⦌, …` is exact in positive degrees.  Then the value at
`⦋0⦌` identifies the homology of the complex of cones with the kernel of the first coboundary.

## Main definitions and results

* `CoherentNerve.AbComplex.vertexCoboundary`, `CoherentNerve.AbComplex.HasExactVertexHomology`;
* `CoherentNerve.AbComplex.exists_primitive_of_vertexValue_zero`: injectivity;
* `CoherentNerve.AbComplex.exists_vertexCoboundary_vertexValue`,
  `CoherentNerve.AbComplex.exists_cycle_of_vertexCoboundary`: the image.
-/

universe v

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite ProductTotalisation DerivedGeometry

namespace CoherentNerve

open AbDiagram

/-- The shift of a family in one degree is the family of its image. -/
theorem shiftPi_single {M : ℤ → Type*} [∀ e, AddCommGroup (M e)] (f : ∀ e, M (e + 1) →+ M e)
    (e : ℤ) (x : M (e + 1)) : shiftPi f (Pi.single (e + 1) x) = Pi.single e (f e x) := by
  funext e'
  change f e' ((Pi.single (e + 1) x : ∀ e, M e) (e' + 1)) = _
  rcases eq_or_ne e' e with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (fun h' => h (by omega)), map_zero, Pi.single_eq_of_ne h]

/-- A family in one degree is sent to zero by the shift if its member is. -/
theorem shiftPi_single_eq_zero {M : ℤ → Type*} [∀ e, AddCommGroup (M e)]
    (f : ∀ e, M (e + 1) →+ M e) {e : ℤ} (x : M e)
    (h : ∀ e' (he : e = e' + 1), f e' (he ▸ x) = 0) : shiftPi f (Pi.single e x) = 0 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [shiftPi_single, show f e' x = 0 from h e' rfl, Pi.single_zero]

/-- A family is a shift if its members are images. -/
theorem exists_shiftPi_eq {M : ℤ → Type*} [∀ e, AddCommGroup (M e)] (f : ∀ e, M (e + 1) →+ M e)
    {c : ∀ e, M e} (h : ∀ e, ∃ y, f e y = c e) : ∃ Y, shiftPi f Y = c := by
  have h' : ∀ e', ∃ Y : M e', ∀ e (he : e' = e + 1), f e (he ▸ Y) = c e := fun e' => by
    obtain ⟨e, rfl⟩ : ∃ e, e' = e + 1 := ⟨e' - 1, by omega⟩
    obtain ⟨y, hy⟩ := h e
    refine ⟨y, fun e₂ he => ?_⟩
    obtain rfl : e₂ = e := by omega
    exact hy
  choose Y hY using h'
  exact ⟨Y, funext fun e => hY (e + 1) e rfl⟩

namespace AbComplex

variable (V : AbComplex SmallSimplex.{v})

/-- The alternating sum of the actions of the faces, on vertices. -/
noncomputable def vertexCoboundary (e : ℤ) (s : ℕ) :
    ((V.obj e).obj (smallSimplex s)).obj (op ⦋0⦌) →+
      ((V.obj e).obj (smallSimplex (s + 1))).obj (op ⦋0⦌) :=
  ∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) •
    (V.obj e).edgeAct (AsSmall.up.map (SimplexCategory.δ i))

/-- The homology groups of the vertices of the values form alternating complexes that are exact
in positive degrees. -/
def HasExactVertexHomology : Prop :=
  ∀ (e : ℤ) (s : ℕ) (x : ((V.obj e).obj (smallSimplex (s + 1))).obj (op ⦋0⦌)),
    (∀ e'', ((V.d e e'').app _).app _ x = 0) →
    (∃ y, ((V.d (e + 1) e).app _).app _ y = V.vertexCoboundary e (s + 1) x) →
      ∃ w, (∀ e'', ((V.d e e'').app _).app _ w = 0) ∧
        ∃ y, ((V.d (e + 1) e).app _).app _ y = x - V.vertexCoboundary e s w

/-- The value of a cone on the simplices under a simplex at the identity. -/
noncomputable abbrev idValue (e : ℤ) (s : ℕ) :
    ((V.underComplex s).obj e).cones ⊤ Δ[0] →+
      ((V.obj e).obj (smallSimplex s)).obj (op ⦋0⦌) :=
  ((V.underComplex s).obj e).vertexValue (Under.mk (𝟙 (smallSimplex s)))

variable {V} (hV : ∀ p, IsFillable (V.valueComplex p))

/-- A family of cycles consists of cycles in each degree. -/
theorem map_d_eq_zero_of_underFamilyD {s : ℕ} {c : V.UnderFamily Δ[0] s}
    (hc : V.underFamilyD Δ[0] s c = 0) (e e'' : ℤ) :
    cones.map ((V.underComplex s).d e e'') (c e) = 0 := by
  by_cases h : e'' + 1 = e
  · subst h
    exact congrFun hc e''
  · exact cones.ext_val fun n σ j d b t =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (V.shape e e'' h _) d)
        ((c e).1 n σ j d b t)

/-- A family of cycles of cones consists of cycles in each degree. -/
theorem map_d_eq_zero_of_coneFamilyD {c : V.ConeFamily Δ[0]} (hc : V.coneFamilyD Δ[0] c = 0)
    (e e'' : ℤ) : cones.map (V.d e e'') (c e) = 0 := by
  by_cases h : e'' + 1 = e
  · subst h
    exact congrFun hc e''
  · exact cones.ext_val fun n σ j d b t =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (V.shape e e'' h _) d)
        ((c e).1 n σ j d b t)

include hV in
/-- The value of a cycle after the coboundary is homologous to the coboundary of its value. -/
theorem exists_vertexCoboundary_idValue_sub (e : ℤ) (s : ℕ) {c : V.UnderFamily Δ[0] s}
    (hc : V.underFamilyD Δ[0] s c = 0) :
    ∃ y, ((V.d (e + 1) e).app _).app _ y =
      V.vertexCoboundary e s (V.idValue e s (c e)) -
        V.idValue e (s + 1) (V.cobound Δ[0] s c e) := by
  have h : ∀ i : Fin (s + 2), ∃ y, ((V.d (e + 1) e).app _).app _ y =
      (V.obj e).edgeAct (AsSmall.up.map (SimplexCategory.δ i)) (V.idValue e s (c e)) -
        V.idValue e (s + 1) (V.pushUnder Δ[0] e (SimplexCategory.δ i) (c e)) := fun i => by
    let g : Under.mk (𝟙 (smallSimplex.{v} s)) ⟶
        (underMap (SimplexCategory.δ i)).obj (Under.mk (𝟙 _)) :=
      Under.homMk (AsSmall.up.map (SimplexCategory.δ i))
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    obtain ⟨y, hy⟩ := exists_edgeAct_vertexValue_sub (V := V.underComplex s)
      (fun p => hV p.right) e (c e) (map_d_eq_zero_of_underFamilyD hc e) g
    refine ⟨y, hy.trans (congrArg₂ (· - ·) (edgeAct_comap (V.obj e) (Under.forget _) g _) ?_)⟩
    refine eq_of_heq ?_
    have key : ∀ (τ : (⊤ : (nerve (SimplexUnder.{v} s)).Subcomplex).obj (op ⦋0⦌)),
        τ.1 = ComposableArrows.mk₀ ((underMap (SimplexCategory.δ i)).obj (Under.mk (𝟙 _))) →
          HEq (((V.underComplex s).obj e).vertexValue
              ((underMap (SimplexCategory.δ i)).obj (Under.mk (𝟙 _))) (c e))
            ((c e).1 0 τ ⟨0⟩ (op ⦋0⦌) (pointSimplex _) (coneEdge 0 _ _)) := by
      rintro ⟨_, _⟩ rfl
      rfl
    exact key ⟨ComposableArrows.mk₀ (Under.mk (𝟙 _)) ⋙ underMap (SimplexCategory.δ i), trivial⟩
      (ComposableArrows.ext₀ rfl)
  choose y hy using h
  refine ⟨∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) • y i, ?_⟩
  let φ := (((V.d (e + 1) e).app (smallSimplex (s + 1))).app (op ⦋0⦌)).hom
  let ψ := V.idValue e (s + 1)
  rw [cobound_eq, map_sum ψ, vertexCoboundary, AddMonoidHom.finsetSum_apply,
    ← Finset.sum_sub_distrib]
  refine (map_sum φ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (φ.map_zsmul _ _).trans ((congrArg _ (hy i)).trans
    ((smul_sub _ _ _).trans (congrArg _ (ψ.map_zsmul _ _).symm)))

include hV in
/-- A family of cycles whose values at the identity are boundaries is a boundary. -/
theorem exists_primitive_of_idValue {s : ℕ} {c : V.UnderFamily Δ[0] s}
    (hc : V.underFamilyD Δ[0] s c = 0)
    (h : ∀ e, ∃ x, ((V.d (e + 1) e).app _).app _ x = V.idValue e s (c e)) :
    ∃ y, V.underFamilyD Δ[0] s y = c := by
  refine exists_shiftPi_eq _ fun e => ?_
  obtain ⟨x, hx⟩ := h e
  exact exists_primitive_of_vertexValue (V := V.underComplex s) Under.mkIdInitial
    (fun p => hV p.right) e (c e) (map_d_eq_zero_of_underFamilyD hc e) x hx

include hV in
/-- The cones under the simplices have exact homology in positive degrees. -/
theorem hasExactHomology_underFamily (hex : V.HasExactVertexHomology) :
    HasExactHomology (V.underFamilyD Δ[0]) (V.cobound Δ[0]) := by
  intro s o ho hy
  obtain ⟨Y, hY⟩ := hy
  have h : ∀ e, ∃ w, (∀ e'', ((V.d e e'').app _).app _ w = 0) ∧
      ∃ y, ((V.d (e + 1) e).app _).app _ y =
        V.idValue e (s + 1) (o e) - V.vertexCoboundary e s w := fun e => by
    refine hex e s _ (fun e'' => app_val_eq_zero (map_d_eq_zero_of_underFamilyD ho e) e''
      ⟨ComposableArrows.mk₀ (Under.mk (𝟙 (smallSimplex (s + 1)))), trivial⟩ ⟨0⟩
      (pointSimplex (op ⦋0⦌)) (coneEdge 0 _ _)) ?_
    obtain ⟨y, hy⟩ := exists_vertexCoboundary_idValue_sub hV e (s + 1) ho
    exact ⟨y + V.idValue (e + 1) (s + 2) (Y (e + 1)),
      ((((V.d (e + 1) e).app _).app _).hom.map_add _ _).trans ((congrArg₂ (· + ·) hy
        (congrArg (V.idValue e (s + 2)) (congrFun hY e))).trans (sub_add_cancel _ _))⟩
  choose w hw y hy using h
  choose c hc hcv using fun e => exists_cycle_vertexValue (V := V.underComplex s)
    Under.mkIdInitial e (w e) (hw e)
  have hc' : V.underFamilyD Δ[0] s c = 0 := by
    funext e
    exact hc (e + 1) e
  refine ⟨c, hc', exists_primitive_of_idValue hV ?_ fun e => ?_⟩
  · rw [(V.underFamilyD Δ[0] (s + 1)).map_sub, ho, underFamilyD_cobound, hc',
      (V.cobound Δ[0] s).map_zero, sub_zero]
  · obtain ⟨y', hy'⟩ := exists_vertexCoboundary_idValue_sub hV e s hc'
    refine ⟨y e + y', ?_⟩
    refine ((((V.d (e + 1) e).app _).app _).hom.map_add _ _).trans
      ((congrArg₂ (· + ·) (hy e) hy').trans (Eq.trans ?_ ((V.idValue e (s + 1)).map_sub _ _).symm))
    rw [show V.idValue e s (c e) = w e from hcv e]
    exact sub_add_sub_cancel _ _ _

include hV in
/-- A family of cycles of cones whose augmentation is a boundary is a boundary. -/
theorem exists_primitive_of_augment (hex : V.HasExactVertexHomology) {γ : V.ConeFamily Δ[0]}
    (hγ : V.coneFamilyD Δ[0] γ = 0) {y : V.UnderFamily Δ[0] 0}
    (hy : V.underFamilyD Δ[0] 0 y = V.augment Δ[0] γ) : ∃ γ', V.coneFamilyD Δ[0] γ' = γ :=
  exists_primitive_of_augmentation cobound_cobound underFamilyD_cobound
    (hasExactHomology_underFamily hV hex) (isAcyclic_totalisation hV) cobound_augment hγ hy

include hV in
/-- A family of cycles under `⦋0⦌` whose coboundary is a boundary is homologous to an
augmentation. -/
theorem exists_augment_sub (hex : V.HasExactVertexHomology) {C : V.UnderFamily Δ[0] 0}
    (hC : V.underFamilyD Δ[0] 0 C = 0) {Y : V.UnderFamily Δ[0] 1}
    (hY : V.underFamilyD Δ[0] 1 Y = V.cobound Δ[0] 0 C) :
    ∃ γ, V.coneFamilyD Δ[0] γ = 0 ∧
      ∃ w, V.underFamilyD Δ[0] 0 w = V.augment Δ[0] γ - C :=
  exists_cycle_of_augmentation cobound_cobound underFamilyD_cobound
    (hasExactHomology_underFamily hV hex) (isAcyclic_totalisation hV) hC hY

/-- The value at the identity of an augmentation is the value at `⦋0⦌`. -/
theorem idValue_augment (γ : V.ConeFamily Δ[0]) (e : ℤ) :
    V.idValue e 0 (V.augment Δ[0] γ e) = (V.obj e).vertexValue (smallSimplex 0) (γ e) := by
  have key : ∀ (τ : (⊤ : (nerve SmallSimplex.{v}).Subcomplex).obj (op ⦋0⦌)),
      τ.1 = ComposableArrows.mk₀ (smallSimplex 0) →
        HEq ((γ e).1 0 τ ⟨0⟩ (op ⦋0⦌) (pointSimplex _) (coneEdge 0 _ _))
          ((V.obj e).vertexValue (smallSimplex 0) (γ e)) := by
    rintro ⟨_, _⟩ rfl
    rfl
  exact eq_of_heq (key ⟨ComposableArrows.mk₀ (Under.mk (𝟙 _)) ⋙ Under.forget _, trivial⟩
    (ComposableArrows.ext₀ rfl))

include hV in
/-- The coboundary of the value at `⦋0⦌` of a cycle of cones is a boundary. -/
theorem exists_vertexCoboundary_vertexValue (e : ℤ) (c : (V.obj e).cones ⊤ Δ[0])
    (hc : ∀ e'', cones.map (V.d e e'') c = 0) :
    ∃ y, ((V.d (e + 1) e).app _).app _ y =
      V.vertexCoboundary e 0 ((V.obj e).vertexValue (smallSimplex 0) c) := by
  have hγ : V.coneFamilyD Δ[0] (Pi.single e c) = 0 :=
    shiftPi_single_eq_zero _ _ fun e' he => by subst he; exact hc e'
  obtain ⟨y, hy⟩ := exists_vertexCoboundary_idValue_sub hV e 0
    (show V.underFamilyD Δ[0] 0 (V.augment Δ[0] (Pi.single e c)) = 0 by
      rw [underFamilyD_augment, hγ, (V.augment Δ[0]).map_zero])
  refine ⟨y, hy.trans ?_⟩
  rw [cobound_augment, Pi.zero_apply, (V.idValue e 1).map_zero, sub_zero, idValue_augment,
    Pi.single_eq_same]

include hV in
/-- A cycle of cones whose value at `⦋0⦌` is a boundary is a boundary, if the vertices have exact
homology. -/
theorem exists_primitive_of_vertexValue_zero (hex : V.HasExactVertexHomology) (e : ℤ)
    (c : (V.obj e).cones ⊤ Δ[0]) (hc : ∀ e'', cones.map (V.d e e'') c = 0)
    (x : ((V.obj (e + 1)).obj (smallSimplex 0)).obj (op ⦋0⦌))
    (hx : ((V.d (e + 1) e).app _).app _ x = (V.obj e).vertexValue (smallSimplex 0) c) :
    ∃ c', cones.map (V.d (e + 1) e) c' = c := by
  have hγ : V.coneFamilyD Δ[0] (Pi.single e c) = 0 :=
    shiftPi_single_eq_zero _ _ fun e' he => by subst he; exact hc e'
  obtain ⟨y, hy⟩ := exists_primitive_of_idValue hV
    (show V.underFamilyD Δ[0] 0 (V.augment Δ[0] (Pi.single e c)) = 0 by
      rw [underFamilyD_augment, hγ, (V.augment Δ[0]).map_zero]) fun e' => by
    rw [idValue_augment]
    by_cases h : e' = e
    · subst h
      rw [Pi.single_eq_same]
      exact ⟨x, hx⟩
    · rw [Pi.single_eq_of_ne h, ((V.obj e').vertexValue _).map_zero]
      exact ⟨0, map_zero _⟩
  obtain ⟨γ', hγ'⟩ := exists_primitive_of_augment hV hex hγ hy
  exact ⟨γ' (e + 1), (congrFun hγ' e).trans (Pi.single_eq_same _ _)⟩

include hV in
/-- A vertex cycle at `⦋0⦌` whose coboundary is a boundary is homologous to the value of a cycle
of cones, if the vertices have exact homology. -/
theorem exists_cycle_of_vertexCoboundary (hex : V.HasExactVertexHomology) (e : ℤ)
    (z : ((V.obj e).obj (smallSimplex 0)).obj (op ⦋0⦌))
    (hz : ∀ e'', ((V.d e e'').app _).app _ z = 0)
    (x : ((V.obj (e + 1)).obj (smallSimplex 1)).obj (op ⦋0⦌))
    (hx : ((V.d (e + 1) e).app _).app _ x = V.vertexCoboundary e 0 z) :
    ∃ c, (∀ e'', cones.map (V.d e e'') c = 0) ∧
      ∃ y, ((V.d (e + 1) e).app _).app _ y = (V.obj e).vertexValue (smallSimplex 0) c - z := by
  obtain ⟨c, hc, hcv⟩ := exists_cycle_vertexValue (V := V.underComplex 0)
    Under.mkIdInitial e z hz
  have hC : V.underFamilyD Δ[0] 0 (Pi.single e c) = 0 :=
    shiftPi_single_eq_zero _ _ fun e' he => by subst he; exact hc e'
  obtain ⟨Y, hY⟩ := exists_primitive_of_idValue hV
    (show V.underFamilyD Δ[0] 1 (V.cobound Δ[0] 0 (Pi.single e c)) = 0 by
      rw [underFamilyD_cobound, hC, (V.cobound Δ[0] 0).map_zero]) fun e' => by
    obtain ⟨y, hy⟩ := exists_vertexCoboundary_idValue_sub hV e' 0 hC
    by_cases h : e' = e
    · subst h
      rw [Pi.single_eq_same, show V.idValue e' 0 c = z from hcv] at hy
      exact ⟨x - y, ((((V.d (e' + 1) e').app _).app _).hom.map_sub x y).trans
        ((congrArg₂ (· - ·) hx hy).trans (sub_sub_cancel _ _))⟩
    · rw [Pi.single_eq_of_ne h, (V.idValue e' 0).map_zero,
        (V.vertexCoboundary e' 0).map_zero, zero_sub] at hy
      exact ⟨-y, ((((V.d (e' + 1) e').app _).app _).hom.map_neg y).trans
        ((congrArg Neg.neg hy).trans (neg_neg _))⟩
  obtain ⟨γ, hγ, w, hw⟩ := exists_augment_sub hV hex hC hY
  refine ⟨γ e, map_d_eq_zero_of_coneFamilyD hγ e, V.idValue (e + 1) 0 (w (e + 1)),
    (congrArg (V.idValue e 0) (congrFun hw e)).trans
      (((V.idValue e 0).map_sub _ _).trans (congrArg₂ (· - ·) (idValue_augment γ e) ?_))⟩
  rw [Pi.single_eq_same]
  exact hcv

end AbComplex

end CoherentNerve
