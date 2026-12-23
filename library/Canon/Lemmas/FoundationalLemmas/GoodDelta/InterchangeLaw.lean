import Canon.Lemmas.FoundationalLemmas.GoodDelta.AxisProduct
import Canon.Lemmas.FoundationalLemmas.GoodDelta.PairAxes

/-!
# The interchange law of two tensor products

In an infinity-category with two compatible tensor products the functor of the active map
`([1], [1]) → ([2], [2])` is read in two orders, rows first or columns first; by Segal's condition
over `([2], [2])` the two tensor products satisfy the interchange law, so they are naturally
equivalent.

## Main results

* `FoundationalLemmas.GoodDelta.areNaturallyEquivalent_axisProducts`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat

namespace FoundationalLemmas.GoodDelta

/-- The edge of `N((Δⁿ)ᵒᵖ)` of a morphism of `Δⁿ`. -/
def arrowEdge {n : ℕ} {I J : Fin n → SimplexCategory} (f : DeltaN.of.{u} I ⟶ DeltaN.of J) :
    Edge (NDelta.pt.{u} J) (NDelta.pt I) :=
  nerve.edgeMk f.op

/-- Functors associated to the edges of two morphisms compose to one of their composite. -/
theorem areNaturallyEquivalent_arrowEdge_comp {n : ℕ} {X : SSet.{u}} {q : X ⟶ NDelta.{u} n}
    (hq : IsCoCartesianFibration q) {I J K : Fin n → SimplexCategory}
    {f : DeltaN.of.{u} I ⟶ DeltaN.of J} {g : DeltaN.of.{u} J ⟶ DeltaN.of K}
    {h : DeltaN.of.{u} I ⟶ DeltaN.of K} (e : f ≫ g = h)
    {F : (fibre q (NDelta.pt K) : SSet.{u}) ⟶ fibre q (NDelta.pt J)}
    {G : (fibre q (NDelta.pt J) : SSet.{u}) ⟶ fibre q (NDelta.pt I)}
    {H : (fibre q (NDelta.pt K) : SSet.{u}) ⟶ fibre q (NDelta.pt I)}
    (hF : IsAssociatedFunctor q (arrowEdge g) F) (hG : IsAssociatedFunctor q (arrowEdge f) G)
    (hH : IsAssociatedFunctor q (arrowEdge h) H) : AreNaturallyEquivalent (F ≫ G) H :=
  IsAssociatedFunctor.areNaturallyEquivalent_comp hq
    (op_comp.symm.trans (congrArg Quiver.Hom.op e)) hF hG hH

/-- Segal's condition at a source of cells that is identified with the corolla. -/
theorem exists_segal_at {n : ℕ} {X : SSet.{u}} {q : X ⟶ NDelta.{u} n} (hq : IsDeltaMonoidal n q)
    {J : Fin n → SimplexCategory} (hJ : J = fun _ => ⦋1⦌) (I : Fin n → SimplexCategory)
    (c : DeltaN.Cell I → (DeltaN.of.{u} J ⟶ DeltaN.of I))
    (hc : ∀ i, c i = eqToHom (congrArg DeltaN.of.{u} hJ) ≫ DeltaN.cellHom I i)
    {K : SSet.{u}} (a : DeltaN.Cell I → (K ⟶ (fibre q (NDelta.pt J) : SSet.{u}))) :
    ∃ w : K ⟶ (fibre q (NDelta.pt I) : SSet.{u}),
      ∀ i (F : (fibre q (NDelta.pt I) : SSet.{u}) ⟶ fibre q (NDelta.pt J)),
        IsAssociatedFunctor q (arrowEdge (c i)) F → AreNaturallyEquivalent (w ≫ F) (a i) := by
  subst hJ
  have := hq.isCoCartesianFibration.1
  suffices key : ∀ a : DeltaN.Cell I → (K ⟶ (fibre q (NDelta.corolla n) : SSet.{u})),
      ∃ w : K ⟶ (fibre q (NDelta.pt I) : SSet.{u}),
        ∀ i (F : (fibre q (NDelta.pt I) : SSet.{u}) ⟶ fibre q (NDelta.corolla n)),
          IsAssociatedFunctor q (NDelta.cellEdge I i) F →
            AreNaturallyEquivalent (w ≫ F) (a i) by
    obtain ⟨w, hw⟩ := key a
    refine ⟨w, fun i F hF => hw i F ?_⟩
    rw [show c i = DeltaN.cellHom I i from (hc i).trans (Category.id_comp _)] at hF
    exact hF
  intro a
  obtain ⟨F₀, hF₀, -, -, G, -, hG⟩ := hq.segal I
  refine ⟨Pi.lift a ≫ G, fun i F hF => ?_⟩
  have k := (hG.comp_left (Pi.lift a)).comp_right (Pi.π _ i)
  simp only [Category.assoc, Category.comp_id, Pi.lift_π] at k
  refine ((hF.areNaturallyEquivalent hq.isCoCartesianFibration rfl (hF₀ i)).comp_left _).trans ?_
  simpa only [Category.assoc] using k

variable {V : SSet.{u}} {p : V ⟶ NDelta.{u} 2}

/-- The fibre over the pair `([a], [b])`. -/
abbrev pairFibre (p : V ⟶ NDelta.{u} 2) (a b : SimplexCategory) : SSet.{u} :=
  (fibre p (NDelta.pt.{u} ![a, b]) : SSet.{u})

/-- The pair `([1], [1])` is the corolla. -/
theorem pair_one_one :
    (![⦋1⦌, ⦋1⦌] : Fin 2 → SimplexCategory) = fun _ => ⦋1⦌ :=
  funext fun k => by fin_cases k <;> rfl

/-- The morphism of the cell `(i, j)` of `([2], [2])`. -/
theorem pairHom_cell (c : DeltaN.Cell ![(⦋2⦌ : SimplexCategory), ⦋2⦌]) :
    pairHom.{u} (SimplexCategory.mkOfSucc (c 0)) (SimplexCategory.mkOfSucc (c 1)) =
      eqToHom (congrArg DeltaN.of.{u} pair_one_one) ≫ DeltaN.cellHom ![⦋2⦌, ⦋2⦌] c := by
  funext k
  change _ = (eqToHom (congrArg DeltaN.of.{u} pair_one_one)) k ≫ _
  rw [eqToHom_apply]
  fin_cases k <;> exact (Category.id_comp _).symm

/-- The cell `(i, j)` of `([2], [2])`. -/
def cellOf (i j : Fin 2) : DeltaN.Cell ![(⦋2⦌ : SimplexCategory), ⦋2⦌] := fun k =>
  match k with
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j

/-- The first tensor product: rows over `([2], [1])`. -/
def IsFirstProduct (p : V ⟶ NDelta.{u} 2)
    (T : pairFibre p ⦋1⦌ ⦋1⦌ ⊗ pairFibre p ⦋1⦌ ⦋1⦌ ⟶ pairFibre p ⦋1⦌ ⦋1⦌) : Prop :=
  IsProductOf p (arrowEdge (pairHom (SimplexCategory.mkOfSucc (0 : Fin 2)) (𝟙 ⦋1⦌)))
    (arrowEdge (pairHom (SimplexCategory.mkOfSucc (1 : Fin 2)) (𝟙 ⦋1⦌)))
    (arrowEdge (pairHom (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌))) T

/-- The second tensor product: columns over `([1], [2])`. -/
def IsSecondProduct (p : V ⟶ NDelta.{u} 2)
    (T : pairFibre p ⦋1⦌ ⦋1⦌ ⊗ pairFibre p ⦋1⦌ ⦋1⦌ ⟶ pairFibre p ⦋1⦌ ⦋1⦌) : Prop :=
  IsProductOf p (arrowEdge (pairHom (𝟙 ⦋1⦌) (SimplexCategory.mkOfSucc (0 : Fin 2))))
    (arrowEdge (pairHom (𝟙 ⦋1⦌) (SimplexCategory.mkOfSucc (1 : Fin 2))))
    (arrowEdge (pairHom (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3)))) T

/-- A product of two edges along a third, read through a family `w`: the value at the third edge
is the product of the values at the two. -/
theorem IsProductOf.comp_left {n : ℕ} {X : SSet.{u}} {q : X ⟶ NDelta.{u} n} [InnerFibration q]
    {s₂ s₁ : (NDelta.{u} n) _⦋0⦌} {c₀ c₁ d : Edge s₂ s₁}
    {T : (fibre q s₁ : SSet.{u}) ⊗ (fibre q s₁ : SSet.{u}) ⟶ (fibre q s₁ : SSet.{u})}
    (h : IsProductOf q c₀ c₁ d T) {F₀ F₁ D : (fibre q s₂ : SSet.{u}) ⟶ (fibre q s₁ : SSet.{u})}
    (h₀ : IsAssociatedFunctor q c₀ F₀) (h₁ : IsAssociatedFunctor q c₁ F₁)
    (hD : IsAssociatedFunctor q d D) {K : SSet.{u}} (w : K ⟶ (fibre q s₂ : SSet.{u}))
    {x y : K ⟶ (fibre q s₁ : SSet.{u})} (hx : AreNaturallyEquivalent (w ≫ F₀) x)
    (hy : AreNaturallyEquivalent (w ≫ F₁) y) :
    AreNaturallyEquivalent (w ≫ D) (lift x y ≫ T) := by
  have k := (h F₀ F₁ D h₀ h₁ hD).comp_left w
  rw [comp_lift_assoc] at k
  exact k.trans ((hx.prod_lift hy).comp_right T)

/-- The value at a composite edge, read through a family `w`. -/
theorem comp_left_arrowEdge {n : ℕ} {X : SSet.{u}} {q : X ⟶ NDelta.{u} n}
    (hq : IsCoCartesianFibration q) {I J L : Fin n → SimplexCategory}
    {f : DeltaN.of.{u} I ⟶ DeltaN.of J} {g : DeltaN.of.{u} J ⟶ DeltaN.of L}
    {h : DeltaN.of.{u} I ⟶ DeltaN.of L} (e : f ≫ g = h)
    {F : (fibre q (NDelta.pt L) : SSet.{u}) ⟶ fibre q (NDelta.pt J)}
    {G : (fibre q (NDelta.pt J) : SSet.{u}) ⟶ fibre q (NDelta.pt I)}
    {H : (fibre q (NDelta.pt L) : SSet.{u}) ⟶ fibre q (NDelta.pt I)}
    (hF : IsAssociatedFunctor q (arrowEdge g) F) (hG : IsAssociatedFunctor q (arrowEdge f) G)
    (hH : IsAssociatedFunctor q (arrowEdge h) H) {K : SSet.{u}}
    (w : K ⟶ (fibre q (NDelta.pt L) : SSet.{u})) :
    AreNaturallyEquivalent ((w ≫ F) ≫ G) (w ≫ H) := by
  rw [Category.assoc]
  exact (areNaturallyEquivalent_arrowEdge_comp hq e hF hG hH).comp_left w

/-- Composites of pairs of maps with given components. -/
theorem pairHom_comp_eq {a₁ a₂ b₁ b₂ c₁ c₂ : SimplexCategory} {f : a₁ ⟶ b₁} {f' : b₁ ⟶ c₁}
    {g : a₂ ⟶ b₂} {g' : b₂ ⟶ c₂} {h : a₁ ⟶ c₁} {h' : a₂ ⟶ c₂} (e : f ≫ f' = h)
    (e' : g ≫ g' = h') : pairHom.{u} f g ≫ pairHom.{u} f' g' = pairHom.{u} h h' := by
  rw [pairHom_comp, e, e']

variable {T₁ T₂ : pairFibre p ⦋1⦌ ⦋1⦌ ⊗ pairFibre p ⦋1⦌ ⦋1⦌ ⟶ pairFibre p ⦋1⦌ ⦋1⦌}

/-- The interchange law: rows first and columns first agree. -/
theorem areNaturallyEquivalent_interchange (hp : IsDeltaMonoidal 2 p)
    (h₁ : IsFirstProduct p T₁) (h₂ : IsSecondProduct p T₂) {K : SSet.{u}}
    (a b c d : K ⟶ pairFibre p ⦋1⦌ ⦋1⦌) :
    AreNaturallyEquivalent (lift (lift a b ≫ T₂) (lift c d ≫ T₂) ≫ T₁)
      (lift (lift a c ≫ T₁) (lift b d ≫ T₁) ≫ T₂) := by
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have tr : ∀ {I J : Fin 2 → SimplexCategory} (f : DeltaN.of.{u} I ⟶ DeltaN.of J),
      ∃ F : (fibre p (NDelta.pt J) : SSet.{u}) ⟶ fibre p (NDelta.pt I),
        IsAssociatedFunctor p (arrowEdge f) F := fun f =>
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hc _
  let s : Fin 2 → ((⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌) := fun i => SimplexCategory.mkOfSucc i
  let δ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ := SimplexCategory.δ (1 : Fin 3)
  choose P hP using fun i => tr (pairHom.{u} (s i) (𝟙 ⦋1⦌))
  obtain ⟨A₁, hA₁⟩ := tr (pairHom.{u} δ (𝟙 ⦋1⦌))
  choose Q hQ using fun j => tr (pairHom.{u} (𝟙 ⦋1⦌) (s j))
  obtain ⟨A₂, hA₂⟩ := tr (pairHom.{u} (𝟙 ⦋1⦌) δ)
  obtain ⟨β, hβ⟩ := tr (pairHom.{u} (𝟙 ⦋2⦌) δ)
  obtain ⟨α, hα⟩ := tr (pairHom.{u} δ (𝟙 ⦋2⦌))
  choose row hrow using fun i => tr (pairHom.{u} (s i) (𝟙 ⦋2⦌))
  choose col hcol using fun j => tr (pairHom.{u} (𝟙 ⦋2⦌) (s j))
  choose mid hmid using fun i => tr (pairHom.{u} (s i) δ)
  choose dim hdim using fun j => tr (pairHom.{u} δ (s j))
  obtain ⟨total, htotal⟩ := tr (pairHom.{u} δ δ)
  obtain ⟨w, hw⟩ := exists_segal_at hp pair_one_one ![⦋2⦌, ⦋2⦌]
    (fun i => pairHom (s (i 0)) (s (i 1))) pairHom_cell
    (fun i => ![![a, b], ![c, d]] (i 0) (i 1))
  have hw' : ∀ i j (F : pairFibre p ⦋2⦌ ⦋2⦌ ⟶ pairFibre p ⦋1⦌ ⦋1⦌),
      IsAssociatedFunctor p (arrowEdge (pairHom.{u} (s i) (s j))) F →
        AreNaturallyEquivalent (w ≫ F) (![![a, b], ![c, d]] i j) :=
    fun i j F hF => hw (cellOf i j) F hF
  have hrowQ : ∀ i j, AreNaturallyEquivalent ((w ≫ row i) ≫ Q j) (![![a, b], ![c, d]] i j) :=
    fun i j => by
      obtain ⟨F, hF⟩ := tr (pairHom.{u} (s i) (s j))
      exact (comp_left_arrowEdge hc (pairHom_comp_eq (Category.id_comp _) (Category.comp_id _))
        (hrow i) (hQ j) hF w).trans (hw' i j F hF)
  have hcolP : ∀ i j, AreNaturallyEquivalent ((w ≫ col j) ≫ P i) (![![a, b], ![c, d]] i j) :=
    fun i j => by
      obtain ⟨F, hF⟩ := tr (pairHom.{u} (s i) (s j))
      exact (comp_left_arrowEdge hc (pairHom_comp_eq (Category.comp_id _) (Category.id_comp _))
        (hcol j) (hP i) hF w).trans (hw' i j F hF)
  -- the transport of a row is the second product of its two cells
  have hmid' : ∀ i, AreNaturallyEquivalent (w ≫ mid i)
      (lift (![![a, b], ![c, d]] i 0) (![![a, b], ![c, d]] i 1) ≫ T₂) := fun i =>
    (comp_left_arrowEdge hc (pairHom_comp_eq (Category.id_comp _) (Category.comp_id _))
      (hrow i) hA₂ (hmid i) w).symm.trans
      (IsProductOf.comp_left h₂ (hQ 0) (hQ 1) hA₂ _ (hrowQ i 0) (hrowQ i 1))
  have hdim' : ∀ j, AreNaturallyEquivalent (w ≫ dim j)
      (lift (![![a, b], ![c, d]] 0 j) (![![a, b], ![c, d]] 1 j) ≫ T₁) := fun j =>
    (comp_left_arrowEdge hc (pairHom_comp_eq (Category.comp_id _) (Category.id_comp _))
      (hcol j) hA₁ (hdim j) w).symm.trans
      (IsProductOf.comp_left h₁ (hP 0) (hP 1) hA₁ _ (hcolP 0 j) (hcolP 1 j))
  have hβP : ∀ i, AreNaturallyEquivalent ((w ≫ β) ≫ P i) (w ≫ mid i) := fun i =>
    comp_left_arrowEdge hc (pairHom_comp_eq (Category.comp_id _) (Category.id_comp _))
      hβ (hP i) (hmid i) w
  have hαQ : ∀ j, AreNaturallyEquivalent ((w ≫ α) ≫ Q j) (w ≫ dim j) := fun j =>
    comp_left_arrowEdge hc (pairHom_comp_eq (Category.id_comp _) (Category.comp_id _))
      hα (hQ j) (hdim j) w
  have rowsFirst : AreNaturallyEquivalent (w ≫ total)
      (lift (lift a b ≫ T₂) (lift c d ≫ T₂) ≫ T₁) :=
    (comp_left_arrowEdge hc (pairHom_comp_eq (Category.comp_id _) (Category.id_comp _))
      hβ hA₁ htotal w).symm.trans
      (IsProductOf.comp_left h₁ (hP 0) (hP 1) hA₁ _ ((hβP 0).trans (hmid' 0))
        ((hβP 1).trans (hmid' 1)))
  have columnsFirst : AreNaturallyEquivalent (w ≫ total)
      (lift (lift a c ≫ T₁) (lift b d ≫ T₁) ≫ T₂) :=
    (comp_left_arrowEdge hc (pairHom_comp_eq (Category.id_comp _) (Category.comp_id _))
      hα hA₂ htotal w).symm.trans
      (IsProductOf.comp_left h₂ (hQ 0) (hQ 1) hA₂ _ ((hαQ 0).trans (hdim' 0))
        ((hαQ 1).trans (hdim' 1)))
  exact rowsFirst.symm.trans columnsFirst

/-- **Two compatible tensor products are naturally equivalent.** -/
theorem areNaturallyEquivalent_axisProducts (hp : IsDeltaMonoidal 2 p)
    (h₁ : IsFirstProduct p T₁) (h₂ : IsSecondProduct p T₂)
    {e₁ e₂ : (pairFibre p ⦋1⦌ ⦋1⦌) _⦋0⦌} (u₁ : HasUnit T₁ e₁) (u₂ : HasUnit T₂ e₂) :
    AreNaturallyEquivalent T₁ T₂ := by
  have := hp.isCoCartesianFibration.1
  exact areNaturallyEquivalent_of_interchange u₁ u₂
    (areNaturallyEquivalent_interchange hp h₁ h₂)

end FoundationalLemmas.GoodDelta
