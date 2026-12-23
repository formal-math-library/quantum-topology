/-
Algebras, active pushforwards and tensor products in pullbacks of the truth values.
-/
import Canon.InfinityCat.ActivePushforward
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra

/-!
# Constant algebras and tensor products of truth values

In a pullback of the symmetric monoidal infinity-category of truth values along the nerve of the
cut functor, a truth value `P` is an algebra over every map to the base, by the constant
section at `P`; its active pushforward along a cocone of active morphisms from the corolla is
again `P`.  In such a pullback over the opposite of `Δ`, every pair of maps of the underlying
infinity-category to itself has a tensor product, which is their disjunction.

## Main results

* `InfinityCat.PropFam.isDeltaAlg_comp_constAlg`: the constant section at a truth value is an
  algebra over every map to the base.
* `InfinityCat.PropFam.exists_isActivePushforward_pullMap`,
  `InfinityCat.PropFam.exists_isActivePushforward_constAlg`: active pushforwards to the fibre
  over the corolla.
* `InfinityCat.PropFam.exists_tensorData`: the data of a tensor product of two maps.
* `InfinityCat.PropFam.fibreVal_of_tensorData`: its truth values are the disjunctions of the
  truth values of the two maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Naturally equivalent maps into a thin simplicial set take the same truth values on
vertices. -/
theorem IsThin.val_iff_of_areNaturallyEquivalent {X Q : SSet.{u}} {val : Q _⦋0⦌ → Prop}
    {adm : Prop → Prop} (hQ : IsThin Q val adm) {f g : X ⟶ Q}
    (h : AreNaturallyEquivalent f g) (z : X _⦋0⦌) : val (f.app _ z) ↔ val (g.app _ z) := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  have h1 := δ_one_component H z
  have h0 := δ_zero_component H z
  constructor
  · intro hv
    have := hQ.2.1 (yonedaEquiv (CartesianMonoidalCategory.lift (const z) (𝟙 Δ[1]) ≫ H))
    rw [h1, h0] at this
    exact this hv
  · intro hv
    obtain ⟨g', -, -, -⟩ := hH z
    have := hQ.2.1 g'.edge
    rw [g'.src_eq, g'.tgt_eq] at this
    have h0' : Q.δ 0 (yonedaEquiv (CartesianMonoidalCategory.lift (const z) (𝟙 Δ[1]) ≫ H)) =
        (ι₁ ≫ H).app _ z := h0
    have h1' : Q.δ 1 (yonedaEquiv (CartesianMonoidalCategory.lift (const z) (𝟙 Δ[1]) ≫ H)) =
        (ι₀ ≫ H).app _ z := h1
    rw [h0', h1'] at this
    exact this hv

namespace PropFam

section Const

variable {n : ℕ} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n))

/-- The constant section at a truth value `P`, restricted along any map `π` to the base, is an
algebra over `π`: the truth value `P` with all its actions on itself. -/
theorem isDeltaAlg_comp_constAlg {O : SSet.{u}} (π : O ⟶ NDelta.{u} n) (P : Prop) :
    IsDeltaAlg π p (π ≫ constAlg sq P) :=
  ⟨(Category.assoc _ _ _).trans ((congrArg (π ≫ ·) (constAlg_comp sq P)).trans
    (Category.comp_id π)), fun e _ hin =>
    ((isDeltaAlg_id_iff sq (constAlg sq P)).2 ⟨P, rfl⟩).2 (π.app _ e) (isCoCartesianEdge_id _) hin⟩

variable {J : Type u} [Category.{0} J]

/-- The constant section at `P`, restricted along the nerve of a functor `W`, is the map given
by the constant families at `P` over `W`. -/
theorem nerveMap_comp_constAlg (W : J ⥤ (DeltaN.{u} n)ᵒᵖ) (P : Prop) :
    nerveMap W ≫ constAlg sq P =
      pullMap (Φ := DeltaN.cut n) sq W (fun _ _ => P) fun _ _ _ _ h => h := by
  refine pull_hom_ext (Φ := DeltaN.cut n) sq ?_ fun k => ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (nerveMap W ≫ ·) (constAlg_comp sq P)).trans
      ((Category.comp_id _).trans (pullMap_comp_snd (Φ := DeltaN.cut n) sq W _ _).symm))
  · obtain ⟨j, rfl⟩ := ComposableArrows.mk₀_surjective k
    exact ((congrArg ((constAlg sq P).app _) (nerveMap_app_mk₀ W j)).trans
      (constAlg_app sq P _)).trans
      (pullMap_app_mk₀ (Φ := DeltaN.cut n) sq W (fun _ _ => P) (fun _ _ _ _ h => h) j).symm

/-- The constant section at `P` on the constant functor at the corolla is the constant map at
the vertex of `P`. -/
theorem pullMap_const_corolla (P : Prop) :
    pullMap (Φ := DeltaN.cut n) sq ((Functor.const J).obj (op (DeltaN.corolla.{u} n)))
      (fun _ _ => P) (fun _ _ _ _ h => h) =
        const (pullVertex (Φ := DeltaN.cut n) sq (op (DeltaN.corolla n)) fun _ => P) := by
  refine pull_hom_ext (Φ := DeltaN.cut n) sq ?_ fun k => ?_
  · exact (pullMap_comp_snd (Φ := DeltaN.cut n) sq _ _ _).trans ((nerveMap_const _).trans
      ((congrArg const (snd_pullVertex (Φ := DeltaN.cut n) sq _ _).symm).trans
        (const_comp _ p).symm))
  · obtain ⟨j, rfl⟩ := ComposableArrows.mk₀_surjective k
    exact (pullMap_app_mk₀ (Φ := DeltaN.cut n) sq _ (fun _ _ => P) (fun _ _ _ _ h => h) j).trans
      (const_app_vertex _ _).symm

/-- The active pushforward of a map given by families of propositions over a functor `W`,
along a cocone of active morphisms from the corolla to the values of `W`, when the disjunction
of the members of each family is the same truth value `Q`: a map from the cylinder that
restricts to the given map over the vertex `0`, is constant at the vertex of `Q` over the
vertex `1`, and whose edges are coCartesian over the active morphisms. -/
theorem exists_isActivePushforward_pullMap (W : J ⥤ (DeltaN.{u} n)ᵒᵖ)
    (fam : ∀ j, Fin ((DeltaN.cut.{u} n).obj (W.obj j)).card → Prop)
    (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'),
      (DeltaN.cut.{u} n).map (W.map f) a = some a' → fam j a → fam j' a')
    (γ : W ⟶ (Functor.const J).obj (op (DeltaN.corolla.{u} n)))
    (hγ : ∀ j, DeltaN.IsActive (γ.app j).unop) (Q : Prop) (hQ : ∀ j, Q ↔ ∃ a, fam j a) :
    ∃ G : nerve J ⊗ Δ[1] ⟶ C, IsActivePushforward p G ∧
      ι₀ ≫ G = pullMap (Φ := DeltaN.cut n) sq W fam hfam ∧
        ι₁ ≫ G =
          const (pullVertex (Φ := DeltaN.cut n) sq (op (DeltaN.corolla n)) fun _ => Q) := by
  let F₀ : J ⥤ Pair (DeltaN.cut.{u} n) := Pair.lift W fam hfam
  let F₁ : J ⥤ Pair (DeltaN.cut.{u} n) :=
    Pair.lift ((Functor.const J).obj (op (DeltaN.corolla.{u} n))) (fun _ _ => Q)
      fun _ _ _ _ h => h
  let θ : F₀ ⟶ F₁ :=
    { app := fun j => ⟨γ.app j, fun a _ _ h => (hQ j).2 ⟨a, h⟩⟩
      naturality := fun j j' f => Subtype.ext (γ.naturality f) }
  refine ⟨nerveHomotopy θ ≫ pairMap (Φ := DeltaN.cut n) sq, fun k => ?_, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
    have e := component_nerveHomotopy_pairMap (Φ := DeltaN.cut n) sq θ j
    refine ⟨(congrArg (IsCoCartesianEdge p) e).mpr
      ((isCoCartesianEdge_pullEdge_iff (Φ := DeltaN.cut n) sq _ _ _ _).2 fun a' =>
        ⟨fun hP => ?_, fun ⟨a, _, h⟩ => (hQ j).2 ⟨a, h⟩⟩), ?_⟩
    · obtain ⟨a, ha⟩ := (hQ j).1 hP
      obtain ⟨a'', ha''⟩ := Option.ne_none_iff_exists'.1
        (DeltaN.cut_map_ne_none_of_isActive (hγ j) a)
      exact ⟨a, ha''.trans (congrArg some (DeltaN.eq_of_numCells_corolla.{u} _ _)), ha⟩
    · exact (congrArg NDelta.IsActiveEdge ((congrArg (p.app _) e).trans
        (snd_pullEdge (Φ := DeltaN.cut n) sq _ _ _ _))).mpr (hγ j)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pairMap (Φ := DeltaN.cut n) sq)
      (ι₀_nerveHomotopy θ)).trans (nerveMap_lift_comp_pairMap (Φ := DeltaN.cut n) sq W _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pairMap (Φ := DeltaN.cut n) sq)
      (ι₁_nerveHomotopy θ)).trans ((nerveMap_lift_comp_pairMap (Φ := DeltaN.cut n) sq _ _ _).trans
        (pullMap_const_corolla sq Q)))

/-- The active pushforward of the constant section at a truth value `P` along a cocone of
active morphisms from the corolla to objects with at least one cell is constant at the vertex
of `P`. -/
theorem exists_isActivePushforward_constAlg (P : Prop) (W : J ⥤ (DeltaN.{u} n)ᵒᵖ)
    (γ : W ⟶ (Functor.const J).obj (op (DeltaN.corolla.{u} n)))
    (hγ : ∀ j, DeltaN.IsActive (γ.app j).unop)
    (hpos : ∀ j, 0 < DeltaN.numCells (W.obj j).unop.shape) :
    ∃ G : nerve J ⊗ Δ[1] ⟶ C, IsActivePushforward p G ∧
      ι₀ ≫ G = nerveMap W ≫ constAlg sq P ∧
        ι₁ ≫ G =
          const (pullVertex (Φ := DeltaN.cut n) sq (op (DeltaN.corolla n)) fun _ => P) := by
  obtain ⟨G, hG, h₀, h₁⟩ := exists_isActivePushforward_pullMap sq W (fun _ _ => P)
    (fun _ _ _ _ h => h) γ hγ P fun j => ⟨fun h => ⟨⟨0, hpos j⟩, h⟩, fun ⟨_, h⟩ => h⟩
  exact ⟨G, hG, h₀.trans (nerveMap_comp_constAlg sq W P).symm, h₁⟩

end Const

/-! ### Tensor products -/

section Tensor

variable {Φ : (DeltaN.{u} 1)ᵒᵖ ⥤ FinPtd.{u}} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}}
  {p : C ⟶ NDelta.{u} 1} (sq : IsPullback t p proj.{u} (baseMap Φ))

include sq in
/-- In a pullback of the truth values along the nerve of a functor `Φ` from the opposite of `Δ`
that sends `[1]` to `⟨1⟩` and the two cells of `[2]` to the maps keeping one point each, every
pair of maps `A`, `B` of the underlying infinity-category to itself is the pair of coordinates
of a map `L` to the fibre over `[2]`, for the functors associated to the edges of the two
cells; the edge of the active morphism `[1] ⟶ [2]` has an associated functor as well. -/
theorem exists_tensorData (h₀ : (Φ.obj (op (DeltaN.corolla 1))).card = 1)
    (he : ∃ e : DeltaN.Cell (fun _ : Fin 1 => ⦋2⦌) ≃
        Fin (Φ.obj (op (DeltaN.of fun _ => ⦋2⦌))).card,
      ∀ c a, (Φ.map (DeltaN.cellHom (fun _ => ⦋2⦌) c).op a).isSome ↔ a = e c)
    (A B : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p) :
    ∃ (F : Fin 2 → ((fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p))
      (T : (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p)
      (L : (deltaUnderlying 1 p : SSet.{u}) ⟶ fibre p (NDelta.pt fun _ => ⦋2⦌)),
      (∀ i, IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => i) (F i)) ∧
        IsAssociatedFunctor p (s := NDelta.pt fun _ => ⦋2⦌) (t := NDelta.corolla 1)
          (nerve.edgeMk (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
            DeltaN.corolla.{u} 1 ⟶ DeltaN.of fun _ => ⦋2⦌))) T ∧
          L ≫ F 0 = A ∧ L ≫ F 1 = B := by
  obtain ⟨e, he⟩ := he
  let f : DeltaN.Cell (fun _ : Fin 1 => ⦋2⦌) →
      (op (DeltaN.of.{u} fun _ : Fin 1 => ⦋2⦌) ⟶ op (DeltaN.corolla.{u} 1)) :=
    fun c => (DeltaN.cellHom _ c).op
  have hiso : IsIso (Pi.lift fun c => pullPushMap sq (f c)) := by
    have h1 := isIso_pi_lift_nerveMap_pushFunctor.{u} h₀ e (fun c => Φ.map (f c)) he
    have h2 : (Pi.lift fun c => pullPushMap sq (f c)) =
        (pullFibreIso sq _).inv ≫ (Pi.lift fun c => nerveMap (pushFunctor.{u} (Φ.map (f c)))) ≫
          Limits.Pi.map (fun _ => (pullFibreIso sq _).hom) := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp [pullPushMap]
    rw [h2]
    infer_instance
  let E := @asIso _ _ _ _ (Pi.lift fun c => pullPushMap sq (f c)) hiso
  have hE : ∀ c, E.hom ≫ Pi.π _ c = pullPushMap sq (f c) := fun c =>
    Pi.lift_π (fun c => pullPushMap sq (f c)) c
  let AB : DeltaN.Cell (fun _ : Fin 1 => ⦋2⦌) →
      ((fibre p (nerveVertex (op (DeltaN.corolla.{u} 1))) : SSet.{u}) ⟶
        fibre p (nerveVertex (op (DeltaN.corolla.{u} 1)))) := fun c => if c 0 = 0 then A else B
  have hπ : ∀ c, (Pi.lift AB ≫ E.inv) ≫ pullPushMap sq (f c) = AB c := fun c =>
    (congrArg ((Pi.lift AB ≫ E.inv) ≫ ·) (hE c).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (Pi.lift AB ≫ ·) (Iso.inv_hom_id_assoc E _)).trans (Pi.lift_π AB c)))
  exact ⟨fun i => pullPushMap sq (f fun _ => i), pullPushMap sq _, Pi.lift AB ≫ E.inv,
    fun i => isAssociatedFunctor_pullPushMap sq _, isAssociatedFunctor_pullPushMap sq _,
    hπ fun _ => 0, hπ fun _ => 1⟩

include sq in
/-- In a pullback of the truth values along the nerve of a functor `Φ` from the opposite of `Δ`
that sends the two cells of `[2]` to the maps keeping one point each and the active morphism
`[1] ⟶ [2]` to a map keeping both points, let `L` be a map from the underlying
infinity-category to the fibre over `[2]` whose coordinates, for functors associated to the
edges of the two cells, are naturally equivalent to `A` and to `B`.  Then `L` followed by a
functor associated to the edge of the active morphism takes, on truth values, the disjunction
of the values of `A` and `B`. -/
theorem fibreVal_of_tensorData
    (he : ∃ e : DeltaN.Cell (fun _ : Fin 1 => ⦋2⦌) ≃
        Fin (Φ.obj (op (DeltaN.of fun _ => ⦋2⦌))).card,
      ∀ c a, (Φ.map (DeltaN.cellHom (fun _ => ⦋2⦌) c).op a).isSome ↔ a = e c)
    (hm : ∀ a, (Φ.map (@Quiver.Hom.op (DeltaN.{u} 1) _ (DeltaN.corolla 1)
      (DeltaN.of fun _ => ⦋2⦌) fun _ => SimplexCategory.δ 1) a).isSome)
    (hthin : IsThin (deltaUnderlying 1 p : SSet.{u}) (fibreVal t (op (DeltaN.corolla 1)))
      fun _ => True)
    {A B : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p}
    {F : Fin 2 → ((fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p)}
    {T : (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p}
    {L : (deltaUnderlying 1 p : SSet.{u}) ⟶ fibre p (NDelta.pt fun _ => ⦋2⦌)}
    (hF : ∀ i, IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => i) (F i))
    (hT : IsAssociatedFunctor p (s := NDelta.pt fun _ => ⦋2⦌) (t := NDelta.corolla 1)
      (nerve.edgeMk (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
        DeltaN.corolla.{u} 1 ⟶ DeltaN.of fun _ => ⦋2⦌))) T)
    (hA : AreNaturallyEquivalent (L ≫ F 0) A) (hB : AreNaturallyEquivalent (L ≫ F 1) B)
    (z : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) :
    fibreVal t (op (DeltaN.corolla 1)) ((L ≫ T).app _ z) ↔
      fibreVal t (op (DeltaN.corolla 1)) (A.app _ z) ∨
        fibreVal t (op (DeltaN.corolla 1)) (B.app _ z) := by
  obtain ⟨e', he'⟩ := he
  obtain ⟨q, hq⟩ := exists_eq_fibreVertex sq (op (DeltaN.of fun _ => ⦋2⦌)) (L.app _ z)
  let e : Fin 2 → Fin (Φ.obj (op (DeltaN.of fun _ : Fin 1 => ⦋2⦌))).card := fun i => e' fun _ => i
  have he : ∀ i a, (Φ.map (DeltaN.cellHom (fun _ : Fin 1 => ⦋2⦌) fun _ => i).op a).isSome ↔
      a = e i := fun i a => he' _ a
  have hsurj : ∀ a, ∃ i, e i = a := by
    intro a
    obtain ⟨c, rfl⟩ := e'.surjective a
    exact ⟨c 0, congrArg e' (funext fun j => by rw [Subsingleton.elim j 0])⟩
  have hFi : ∀ i, fibreVal t (op (DeltaN.corolla 1)) ((L ≫ F i).app _ z) ↔ q (e i) := by
    intro i
    refine (iff_of_eq (congrArg (fibreVal t (op (DeltaN.corolla 1)))
      ((congrArg ((F i).app _) hq).trans
        (IsAssociatedFunctor.app_fibreVertex sq (hF i) q)))).trans
      ((fibreVal_fibreVertex sq _ _).trans ⟨?_, fun hqi => ?_⟩)
    · rintro ⟨a', a, ha, hqa⟩
      have : a = e i := (he i a).1 (by rw [ha]; rfl)
      exact this ▸ hqa
    · obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 ((he i (e i)).2 rfl)
      exact ⟨a', e i, ha', hqi⟩
  have hTz : fibreVal t (op (DeltaN.corolla 1)) ((L ≫ T).app _ z) ↔ q (e 0) ∨ q (e 1) := by
    refine (iff_of_eq (congrArg (fibreVal t (op (DeltaN.corolla 1)))
      ((congrArg (T.app _) hq).trans (IsAssociatedFunctor.app_fibreVertex sq hT q)))).trans
      ((fibreVal_fibreVertex sq _ _).trans ⟨?_, ?_⟩)
    · rintro ⟨a', a, -, hqa⟩
      obtain ⟨i, rfl⟩ := hsurj a
      have key : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      rcases key i with rfl | rfl
      · exact Or.inl hqa
      · exact Or.inr hqa
    · rintro (hq0 | hq1)
      · obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (hm (e 0))
        exact ⟨a', e 0, ha', hq0⟩
      · obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (hm (e 1))
        exact ⟨a', e 1, ha', hq1⟩
  exact hTz.trans (or_congr ((hFi 0).symm.trans (hthin.val_iff_of_areNaturallyEquivalent hA z))
    ((hFi 1).symm.trans (hthin.val_iff_of_areNaturallyEquivalent hB z)))

end Tensor

end PropFam

end InfinityCat
