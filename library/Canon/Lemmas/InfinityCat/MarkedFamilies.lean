import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianMarkedFibrewise

/-!
# Families in the fibres of a coCartesian fibration, with coCartesian transition maps

Let `q : X ⟶ S` be a coCartesian fibration over a quasicategory, `χ : D ⟶ S` a map and `T` a
simplicial set.  The simplicial set over `D` whose simplices over `σ` are the maps from `T ⊗ Δ[n]`
to `X` over `χ` along `σ` sending every edge of `Δ[n]`, at each vertex of `T`, to a coCartesian
edge is a left fibration.  It classifies the functor sending `d` to the space of diagrams of
shape `T` in the fibre of `q` over `χ d`.

## Main results

* `InfinityCat.markedFamilies`: the simplicial set over `D`.
* `InfinityCat.exists_hom_markedFamilies`, `InfinityCat.markedFamilies_hom_ext`: maps into it.
* `InfinityCat.leftFibrations_markedFamiliesProj`: it is a left fibration over `D`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S D L T : SSet.{u}} {q : X ⟶ S} {χ : D ⟶ S}

/-- The simplices over `D` of families indexed by `T` of objects in the fibres of `q` over `χ`,
all of whose edges are families of coCartesian edges. -/
noncomputable def markedFamilies (q : X ⟶ S) (χ : D ⟶ S) (T : SSet.{u}) :
    ((ihom T).obj X ⊗ D).Subcomplex where
  obj Δ := {x | x.1 ∈ (markedHom q (∅ : Set (T _⦋1⦌))).obj Δ ∧
    ((ihom T).map q).app Δ x.1 = (χ ≫ MonoidalClosed.curry (snd T S)).app Δ x.2}
  map {Δ Δ'} φ x hx := by
    refine ⟨(markedHom q _).map φ hx.1, ?_⟩
    refine (NatTrans.naturality_apply ((ihom T).map q) φ x.1).trans ?_
    rw [hx.2]
    exact (NatTrans.naturality_apply (χ ≫ MonoidalClosed.curry (snd T S)) φ x.2).symm

/-- The projection of the marked families to `D`. -/
noncomputable abbrev markedFamiliesProj (q : X ⟶ S) (χ : D ⟶ S) (T : SSet.{u}) :
    (markedFamilies q χ T : SSet.{u}) ⟶ D :=
  (markedFamilies q χ T).ι ≫ snd _ _

/-- The family of a map to the marked families. -/
noncomputable abbrev markedFamiliesMap (h : L ⟶ (markedFamilies q χ T : SSet.{u})) :
    T ⊗ L ⟶ X :=
  MonoidalClosed.uncurry (h ≫ (markedFamilies q χ T).ι ≫ fst _ _)

/-- The family of a map to the marked families lies over `χ`. -/
theorem markedFamiliesMap_comp (h : L ⟶ (markedFamilies q χ T : SSet.{u})) :
    markedFamiliesMap h ≫ q = snd T L ≫ (h ≫ markedFamiliesProj q χ T) ≫ χ := by
  have hh : (h ≫ (markedFamilies q χ T).ι ≫ fst _ _) ≫ (ihom T).map q =
      ((h ≫ markedFamiliesProj q χ T) ≫ χ) ≫ MonoidalClosed.curry (snd T S) := by
    ext Δ x
    exact (h.app Δ x).2.2
  rw [← MonoidalClosed.uncurry_natural_right, hh, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, whiskerLeft_snd]

/-- The family of a map to the marked families sends every edge of the domain, at each vertex of
`T`, to a coCartesian edge. -/
theorem isCoCartesianEdge_markedFamiliesMap (h : L ⟶ (markedFamilies q χ T : SSet.{u}))
    (t : T _⦋0⦌) (e : L _⦋1⦌) :
    IsCoCartesianEdge q ((markedFamiliesMap h).app _ (T.σ 0 t, e)) :=
  (range_le_markedHom_iff q (∅ : Set (T _⦋1⦌)) _).1
    (by rintro Δ _ ⟨x, rfl⟩; exact (h.app Δ x).2.1) (T.σ 0 t, e)
    (Or.inr ⟨Set.mem_univ _, t, rfl⟩)

/-- A family with coCartesian transition maps is a map to the marked families. -/
theorem exists_hom_markedFamilies (F : T ⊗ L ⟶ X) (c : L ⟶ D)
    (hF : F ≫ q = snd T L ≫ c ≫ χ)
    (hM : ∀ (t : T _⦋0⦌) (e : L _⦋1⦌), IsCoCartesianEdge q (F.app _ (T.σ 0 t, e))) :
    ∃ h : L ⟶ (markedFamilies q χ T : SSet.{u}),
      markedFamiliesMap h = F ∧ h ≫ markedFamiliesProj q χ T = c := by
  have hc : MonoidalClosed.curry F ≫ (ihom T).map q =
      c ≫ χ ≫ MonoidalClosed.curry (snd T S) := by
    rw [← MonoidalClosed.curry_natural_right, hF, ← Category.assoc c,
      ← MonoidalClosed.curry_natural_left, whiskerLeft_snd]
  have hm := (range_le_markedHom_iff q (∅ : Set (T _⦋1⦌)) (MonoidalClosed.curry F)).2 (by
    rintro ⟨t, e⟩ (h | ⟨-, b, rfl⟩)
    · exact absurd h.1 (Set.notMem_empty _)
    · rw [MonoidalClosed.uncurry_curry]
      exact hM b e)
  have hr : Subcomplex.range (lift (MonoidalClosed.curry F) c) ≤ markedFamilies q χ T := by
    rintro Δ _ ⟨x, rfl⟩
    exact ⟨hm _ ⟨x, rfl⟩, ConcreteCategory.congr_hom (NatTrans.congr_app hc Δ) x⟩
  refine ⟨Subcomplex.lift (lift (MonoidalClosed.curry F) c) hr, ?_, ?_⟩
  · rw [markedFamiliesMap, Subcomplex.lift_ι_assoc, lift_fst, MonoidalClosed.uncurry_curry]
  · rw [markedFamiliesProj, Subcomplex.lift_ι_assoc, lift_snd]

/-- Maps to the marked families are determined by their families and their projections. -/
theorem markedFamilies_hom_ext {h h' : L ⟶ (markedFamilies q χ T : SSet.{u})}
    (e₁ : markedFamiliesMap h = markedFamiliesMap h')
    (e₂ : h ≫ markedFamiliesProj q χ T = h' ≫ markedFamiliesProj q χ T) : h = h' := by
  rw [← cancel_mono (markedFamilies q χ T).ι]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc]
    exact MonoidalClosed.uncurry_injective e₁
  · rw [Category.assoc, Category.assoc]
    exact e₂

/-- The family of a composite. -/
theorem markedFamiliesMap_whiskerLeft {K : SSet.{u}} (a : K ⟶ L)
    (h : L ⟶ (markedFamilies q χ T : SSet.{u})) :
    markedFamiliesMap (a ≫ h) = T ◁ a ≫ markedFamiliesMap h := by
  rw [markedFamiliesMap, Category.assoc, MonoidalClosed.uncurry_natural_left]

/-- In a horn missing neither its first edges nor a face opposite to the last vertex, coCartesian
edges propagate to the whole simplex. -/
theorem isCoCartesianEdge_of_horn [Quasicategory S] (hq : InnerFibration q) {n : ℕ}
    {i : Fin (n + 3)} (hi : i < Fin.last (n + 2)) (ψ : Δ[n + 2] ⟶ X)
    (h : ∀ e : (Δ[n + 2] : SSet.{u}) _⦋1⦌, e ∈ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj _ →
      IsCoCartesianEdge q (ψ.app _ e))
    (e : (Δ[n + 2] : SSet.{u}) _⦋1⦌) : IsCoCartesianEdge q (ψ.app _ e) := by
  let a : Fin (n + 3) := stdSimplex.asOrderHom e 0
  let b : Fin (n + 3) := stdSimplex.asOrderHom e 1
  have hab : a ≤ b := (stdSimplex.asOrderHom e).monotone (Fin.zero_le _)
  -- an edge at the vertex `i` lies in the horn
  have hmem : ∀ (x y : Fin (n + 3)) (hxy : x ≤ y), (x = i ∨ y = i) →
      (stdSimplex.edge.{u} (n + 2) x y hxy) ∈
        (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj _ := fun x y hxy hi' =>
    (horn.edge (n + 2) i x y hxy (by
      rcases hi' with rfl | rfl
      · simpa using (Finset.card_le_two (a := x) (b := y)).trans (by omega)
      · rw [Finset.insert_comm, show ({y, y} : Finset (Fin (n + 3))) = {y} by simp]
        exact (Finset.card_le_two (a := x) (b := y)).trans (by omega))).2
  have hface : ∀ (τ : (Δ[n + 2] : SSet.{u}) _⦋2⦌) (j : Fin 3) (x y : Fin (n + 3)) (hxy : x ≤ y),
      stdSimplex.asOrderHom ((Δ[n + 2] : SSet.{u}).δ j τ) 0 = x →
      stdSimplex.asOrderHom ((Δ[n + 2] : SSet.{u}).δ j τ) 1 = y →
      X.δ j (ψ.app _ τ) = ψ.app _ (stdSimplex.edge (n + 2) x y hxy) := fun τ j x y hxy hx hy => by
    rw [← δ_naturality_apply]
    exact congrArg _ (CoCartesianCancel.edge_ext hx hy)
  have hedge : e = stdSimplex.edge (n + 2) a b hab := CoCartesianCancel.edge_ext rfl rfl
  rcases le_or_gt i a with hia | hia
  · let τ : (Δ[n + 2] : SSet.{u}) _⦋2⦌ := stdSimplex.triangle i a b hia hab
    have h₂ := IsCoCartesianEdge.second_of_triangle hq (ψ.app _ τ)
      ((hface τ 2 i a hia rfl rfl).symm ▸ h _ (hmem _ _ _ (Or.inl rfl)))
      ((hface τ 1 i b (hia.trans hab) rfl rfl).symm ▸ h _ (hmem _ _ _ (Or.inl rfl)))
    rw [hedge]
    exact hface τ 0 a b hab rfl rfl ▸ h₂
  rcases le_or_gt b i with hbi | hbi
  · refine h e ?_
    rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
    refine ⟨Fin.last _, ?_⟩
    rintro (⟨k, hk⟩ | hk)
    · have hle : stdSimplex.asOrderHom e k ≤ i := by
        refine le_trans ?_ hbi
        exact (stdSimplex.asOrderHom e).monotone (Fin.le_last k)
      exact absurd (hk.ge.trans hle) (not_le.2 hi)
    · exact absurd hk hi.ne'
  · let τ : (Δ[n + 2] : SSet.{u}) _⦋2⦌ := stdSimplex.triangle a i b hia.le hbi.le
    have h₁ := IsCoCartesianEdge.long_of_triangle hq (ψ.app _ τ)
      ((hface τ 2 a i hia.le rfl rfl).symm ▸ h _ (hmem _ _ _ (Or.inr rfl)))
      ((hface τ 0 i b hbi.le rfl rfl).symm ▸ h _ (hmem _ _ _ (Or.inl rfl)))
    rw [hedge]
    exact hface τ 1 a b hab rfl rfl ▸ h₁

/-- The marked families form a left fibration over `D`. -/
theorem leftFibrations_markedFamiliesProj [Quasicategory S] (hq : IsCoCartesianFibration q)
    (χ : D ⟶ S) (T : SSet.{u}) : leftFibrations (markedFamiliesProj q χ T) := by
  suffices key : ∀ (n : ℕ) (i : Fin (n + 2)), i < Fin.last (n + 1) →
      HasLiftingProperty (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
        (markedFamiliesProj q χ T) by
    rintro _ _ _ ⟨i, hi⟩
    exact key _ i hi
  intro n i hi
  refine ⟨fun {a b} w => ?_⟩
  have := hq.1
  let F₀ := markedFamiliesMap a
  let g : T ⊗ Δ[n + 1] ⟶ S := snd _ _ ≫ b ≫ χ
  have hF₀ : F₀ ≫ q = T ◁ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ g := by
    rw [markedFamiliesMap_comp, w.w, whiskerLeft_snd_assoc, Category.assoc]
  suffices h : ∃ F : T ⊗ Δ[n + 1] ⟶ X,
      T ◁ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ F = F₀ ∧ F ≫ q = g ∧
      ∀ (t : T _⦋0⦌) (e : (Δ[n + 1] : SSet.{u}) _⦋1⦌),
        IsCoCartesianEdge q (F.app _ (T.σ 0 t, e)) by
    obtain ⟨F, hF, hFq, hFM⟩ := h
    obtain ⟨l, hl, hlp⟩ := exists_hom_markedFamilies F b hFq hFM
    refine ⟨⟨⟨l, markedFamilies_hom_ext ?_ ?_, hlp⟩⟩⟩
    · rw [markedFamiliesMap_whiskerLeft, hl, hF]
    · rw [Category.assoc, hlp, w.w]
  rcases n with _ | n
  · obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
    let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let P := (⊥ : T.Subcomplex).unionProd (Subcomplex.ofSimplex z)
    have hP : ∀ {Δ : SimplexCategoryᵒᵖ} (x : (P : SSet.{u}).obj Δ),
        x.1.2 ∈ (Subcomplex.ofSimplex z).obj Δ := fun x =>
      ((Subcomplex.mem_unionProd_iff _ _ _).1 x.2).resolve_right fun h => h
    have hz : ∀ {Δ : SimplexCategoryᵒᵖ} (y : (Δ[1] : SSet.{u}).obj Δ),
        y ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj Δ ↔
          y ∈ (Subcomplex.ofSimplex z).obj Δ := fun {Δ} y => by
      constructor
      · intro hy
        have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app horn_one_zero_ι Δ)
          (⟨y, hy⟩ : (Λ[1, 0] : SSet.{u}).obj Δ)
        exact (congrArg (· ∈ (Subcomplex.ofSimplex z).obj Δ) h₀).mpr
          ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩)
      · rw [Subcomplex.mem_ofSimplex_obj_iff]
        rintro ⟨r, rfl⟩
        exact (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).map r.op hornZeroVertex.2
    let r : (P : SSet.{u}) ⟶ T ⊗ (Λ[1, 0] : SSet.{u}) :=
      lift (P.ι ≫ fst _ _) (Subcomplex.lift (P.ι ≫ snd _ _) (by
        rintro Δ _ ⟨x, rfl⟩
        exact (hz _).2 (hP x)))
    obtain ⟨F, hF, hFq, hFM⟩ :=
      exists_transport_from_vertex_zero hq 1 (⊥ : T.Subcomplex) ∅ g (r ≫ F₀)
        (by rw [Category.assoc, hF₀]; rfl)
        (by
          rintro e (h | ⟨-, t, ht⟩)
          · exact absurd h.1 (Set.notMem_empty _)
          · change IsCoCartesianEdge q (F₀.app _ (e.1.1, _))
            rw [ht]
            exact isCoCartesianEdge_markedFamiliesMap a t _)
    refine ⟨F, ?_, hFq, fun t e => hFM _ (Or.inr ⟨Set.mem_univ _, t, rfl⟩)⟩
    ext Δ ⟨t, y⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hF Δ)
      ⟨(t, y.1), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((hz _).1 y.2))⟩
  · obtain ⟨F, hF, hFq⟩ : ∃ F : T ⊗ Δ[n + 2] ⟶ X,
        T ◁ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ F = F₀ ∧ F ≫ q = g := by
      rcases eq_or_ne i 0 with rfl | h0
      · exact hq.exists_family_horn_filler F₀ g hF₀
          fun t => isCoCartesianEdge_markedFamiliesMap a t _
      · have hh : HasLiftingProperty
            (T ◁ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι) q :=
          (innerAnodyneExtensions.whiskerLeft
            (fun _ _ _ hf => hf _ (horn_ι_mem_innerHornInclusions (Fin.pos_iff_ne_zero.2 h0) hi))
            T) _ hq.1.mem
        have sq : CommSq F₀ (T ◁ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι) q g := ⟨hF₀⟩
        exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
    refine ⟨F, hF, hFq, fun t e => ?_⟩
    have hψ : ∀ e, (lift (SSet.const t) (𝟙 Δ[n + 2]) ≫ F).app _ e = F.app _ (T.σ 0 t, e) :=
      fun e => congrArg (fun w => F.app _ (w, e)) (const_app_one (A := Δ[n + 2]) t e)
    rw [← hψ]
    refine isCoCartesianEdge_of_horn hq.1 hi _ (fun e he => ?_) e
    rw [hψ]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF _)
      ((T.σ 0 t, ⟨e, he⟩) : (T ⊗ (Λ[n + 2, i] : SSet.{u})) _⦋1⦌)).symm ▸
      isCoCartesianEdge_markedFamiliesMap a t _

end InfinityCat
