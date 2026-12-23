import Canon.Lemmas.InfinityCat.PrLExchange.AdjointableAlong

/-!
# Cartesian arrows from one adjunction

Let a category over a square have two rows with the same category `C` over `Fin 2`.  If pushing
forward from the first row to the second has a right adjoint over `Fin 2` that keeps coCartesian
arrows, then the square preserves Cartesian arrows.

## Main results

* `InfinityCat.preservesCartesianAlong_of_adjunction`
-/

universe w v v₁ u₁ v₂ u₂ u

open CategoryTheory CategoryTheory.Functor

noncomputable section

namespace InfinityCat

section Thin

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] [Quiver.IsThin 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {π : 𝒳 ⥤ 𝒮} {R S : 𝒮} {a b c : 𝒳}

/-- Over a thin category an arrow lies over every arrow between the objects below. -/
theorem isHomLift_of_isThin (f : R ⟶ S) (φ : a ⟶ b) (ha : π.obj a = R) (hb : π.obj b = S) :
    π.IsHomLift f φ := by
  subst ha hb
  exact Subsingleton.elim (π.map φ) f ▸ IsHomLift.map π φ

/-- Over a thin category it does not matter over which arrow an arrow is coCartesian. -/
theorem isStronglyCocartesian_of_isThin {R' S' : 𝒮} {f : R ⟶ S} {φ : a ⟶ b}
    (h : π.IsStronglyCocartesian f φ) (f' : R' ⟶ S') (ha : π.obj a = R') (hb : π.obj b = S') :
    π.IsStronglyCocartesian f' φ := by
  obtain rfl := IsHomLift.domain_eq π f φ
  obtain rfl := IsHomLift.codomain_eq π f φ
  subst ha hb
  exact Subsingleton.elim f f' ▸ h

/-- Over a thin category an arrow factors uniquely through a coCartesian one if the objects below
allow it. -/
theorem existsUnique_comp_eq_of_isThin {f : R ⟶ S} {φ : a ⟶ b} (h : π.IsStronglyCocartesian f φ)
    (g : π.obj b ⟶ π.obj c) (ψ : a ⟶ c) : ∃! χ : b ⟶ c, φ ≫ χ = ψ := by
  obtain rfl := IsHomLift.domain_eq π f φ
  obtain rfl := IsHomLift.codomain_eq π f φ
  have := isHomLift_of_isThin (π := π) (f ≫ g) ψ rfl rfl
  obtain ⟨χ, ⟨-, hχ⟩, hu⟩ := h.universal_property' g ψ
  exact ⟨χ, hχ, fun χ' hχ' => hu χ' ⟨isHomLift_of_isThin g χ' rfl rfl, hχ'⟩⟩

end Thin

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {π : 𝒳 ⥤ SquareCorner.{u}} {C : Type w} [Category.{v} C]
  {P : C ⥤ Fin 2} {J : Fin 2 → C ⥤ 𝒳} {A T : C ⥤ C}

/-- An object of a row that is isomorphic to one over `(i, j)` lies over `j`. -/
theorem obj_eq_of_row_iso (hJ : ∀ i c, π.obj ((J i).obj c) = squareCorner i (P.obj c)) {i j : Fin 2}
    {c : C} {x : 𝒳} (e : (J i).obj c ≅ x) (hx : π.obj x = squareCorner i j) : P.obj c = j :=
  congrArg (fun k : SquareCorner.{u} => k.down.2)
    ((hJ i c).symm.trans ((π.mapIso e).to_eq.trans hx))

/-- The arrow from the first row to the second that the counit gives. -/
abbrev rowCounit (adj : A ⊣ T) (α : J 0 ⟶ A ⋙ J 1) (y : C) :
    (J 0).obj (T.obj y) ⟶ (J 1).obj y :=
  α.app (T.obj y) ≫ (J 1).map (adj.counit.app y)

/-- The counits between the rows are natural. -/
theorem map_comp_rowCounit (adj : A ⊣ T) (α : J 0 ⟶ A ⋙ J 1) {y z : C} (g : y ⟶ z) :
    (J 0).map (T.map g) ≫ rowCounit adj α z = rowCounit adj α y ≫ (J 1).map g := by
  rw [rowCounit, α.naturality_assoc, Functor.comp_map, ← (J 1).map_comp, adj.counit_naturality,
    (J 1).map_comp, ← Category.assoc]

/-- **Arrows from the first row to the second** are arrows to the right adjoint. -/
theorem existsUnique_adjunct (hJ : ∀ i c, π.obj ((J i).obj c) = squareCorner i (P.obj c))
    [(J 1).Full] [(J 1).Faithful] (adj : A ⊣ T) (α : J 0 ⟶ A ⋙ J 1)
    (hA : ∀ c, P.obj (A.obj c) = P.obj c)
    (hα : ∀ c, π.IsStronglyCocartesian (π.map (α.app c)) (α.app c)) {x y : C}
    (ψ : (J 0).obj x ⟶ (J 1).obj y) :
    ∃! m : x ⟶ T.obj y, (J 0).map m ≫ rowCounit adj α y = ψ := by
  have h : P.obj x ≤ P.obj y := by
    have h := leOfHom (π.map ψ)
    rw [hJ, hJ] at h
    exact h.2
  have g : π.obj ((A ⋙ J 1).obj x) ⟶ π.obj ((J 1).obj y) := homOfLE (by
    rw [hJ, comp_obj, hJ, hA]
    exact ⟨le_rfl, h⟩)
  have hm (m : x ⟶ T.obj y) : (J 0).map m ≫ rowCounit adj α y =
      α.app x ≫ (J 1).map ((adj.homEquiv x y).symm m) := by
    rw [rowCounit, α.naturality_assoc, adj.homEquiv_counit, (J 1).map_comp]
    rfl
  obtain ⟨χ, hχ, hu⟩ := existsUnique_comp_eq_of_isThin (hα x) g ψ
  refine ⟨adj.homEquiv x y ((J 1).preimage χ), ?_, fun m h' => ?_⟩
  · beta_reduce
    rw [hm, Equiv.symm_apply_apply, map_preimage, hχ]
  · rw [← hu _ ((hm m).symm.trans h'), preimage_map, Equiv.apply_symm_apply]

/-- The counit is Cartesian between the rows. -/
theorem isCartesian_row_counit (hJ : ∀ i c, π.obj ((J i).obj c) = squareCorner i (P.obj c))
    [(J 0).Full] [(J 1).Full] [(J 1).Faithful]
    (hsurj : ∀ i j x, π.obj x = squareCorner i j → ∃ c, Nonempty ((J i).obj c ≅ x))
    (adj : A ⊣ T) (hT : ∀ c, P.obj (T.obj c) = P.obj c) (α : J 0 ⟶ A ⋙ J 1)
    (hA : ∀ c, P.obj (A.obj c) = P.obj c)
    (hα : ∀ c, π.IsStronglyCocartesian (π.map (α.app c)) (α.app c)) {y : C} {j : Fin 2}
    (hy : P.obj y = j) (f : squareCorner.{u} 0 j ⟶ squareCorner 1 j) :
    π.IsCartesian f (rowCounit adj α y) := by
  have h₀ : π.obj ((J 0).obj (T.obj y)) = squareCorner 0 j := by rw [hJ, hT, hy]
  have := isHomLift_of_isThin f (rowCounit adj α y) h₀
    (by rw [hJ, hy])
  refine { universal_property := fun {a} κ hκ => ?_ }
  have ha := IsHomLift.domain_eq π f κ
  obtain ⟨x, ⟨i⟩⟩ := hsurj 0 j a ha
  obtain ⟨m, hm, hu⟩ := existsUnique_adjunct hJ adj α hA hα (i.hom ≫ κ)
  refine ⟨i.inv ≫ (J 0).map m, ⟨isHomLift_of_isThin _ _ ha h₀, ?_⟩, fun χ ⟨_, hχ⟩ => ?_⟩
  · rw [Category.assoc, hm, i.inv_hom_id_assoc]
  · rw [← hu ((J 0).preimage (i.hom ≫ χ)) (by
      beta_reduce
      rw [map_preimage, Category.assoc, hχ]), map_preimage, i.inv_hom_id_assoc]

/-- An arrow that is coCartesian in the first row is so in the second. -/
theorem isStronglyCocartesian_row (hJ : ∀ i c, π.obj ((J i).obj c) = squareCorner i (P.obj c))
    [(J 0).Full] [(J 0).Faithful] [(J 1).Full] [(J 1).Faithful]
    (hsurj : ∀ i j x, π.obj x = squareCorner i j → ∃ c, Nonempty ((J i).obj c ≅ x))
    {y z : C} {g : y ⟶ z} {f : squareCorner.{u} 0 (P.obj y) ⟶ squareCorner 0 (P.obj z)}
    (hg : π.IsStronglyCocartesian f ((J 0).map g))
    (f' : squareCorner.{u} 1 (P.obj y) ⟶ squareCorner 1 (P.obj z)) :
    π.IsStronglyCocartesian f' ((J 1).map g) := by
  have := isHomLift_of_isThin f' ((J 1).map g) (hJ 1 y) (hJ 1 z)
  refine { universal_property' := fun {b} k ψ _ => ?_ }
  have hk := leOfHom k
  have hb : π.obj b = squareCorner 1 (π.obj b).down.2 :=
    ULift.ext _ _ (Prod.ext (le_antisymm (Fin.le_last _) hk.1) rfl)
  obtain ⟨x, ⟨i⟩⟩ := hsurj 1 _ b hb
  have hx := obj_eq_of_row_iso hJ i hb
  have k' : π.obj ((J 0).obj z) ⟶ π.obj ((J 0).obj x) := homOfLE (by
    rw [hJ, hJ, hx]
    exact ⟨le_rfl, hk.2⟩)
  obtain ⟨χ, hχ, hu⟩ := existsUnique_comp_eq_of_isThin hg k'
    ((J 0).map ((J 1).preimage (ψ ≫ i.inv)))
  have hχ' : g ≫ (J 0).preimage χ = (J 1).preimage (ψ ≫ i.inv) :=
    (J 0).map_injective (by rw [map_comp, map_preimage, hχ])
  refine ⟨(J 1).map ((J 0).preimage χ) ≫ i.hom, ⟨isHomLift_of_isThin _ _ (hJ 1 z) rfl, ?_⟩,
    fun n ⟨_, hn⟩ => ?_⟩
  · rw [← map_comp_assoc, hχ', map_preimage, Category.assoc, i.inv_hom_id, Category.comp_id]
  · rw [← hu ((J 0).map ((J 1).preimage (n ≫ i.inv))) (by
      beta_reduce
      rw [← map_comp]
      congr 1
      exact (J 1).map_injective (by rw [map_comp, map_preimage, map_preimage, ← hn,
        Category.assoc])), preimage_map, map_preimage, Category.assoc, i.inv_hom_id,
      Category.comp_id]

/-- **A square preserves Cartesian arrows** if the pushforward between its two rows has a right
adjoint that keeps coCartesian arrows. -/
theorem preservesCartesianAlong_of_adjunction (hπ : π.HasCocartesianLifts)
    (hJ : ∀ i c, π.obj ((J i).obj c) = squareCorner i (P.obj c))
    (hfull : ∀ i, (J i).Full) (hfaithful : ∀ i, (J i).Faithful)
    (hsurj : ∀ i j x, π.obj x = squareCorner i j → ∃ c, Nonempty ((J i).obj c ≅ x))
    (adj : A ⊣ T) (hT : ∀ c, P.obj (T.obj c) = P.obj c)
    (hTc : ∀ {c d : C} (f : c ⟶ d), π.IsStronglyCocartesian (π.map ((J 0).map f)) ((J 0).map f) →
      π.IsStronglyCocartesian (π.map ((J 0).map (T.map f))) ((J 0).map (T.map f)))
    (α : J 0 ⟶ A ⋙ J 1) (hA : ∀ c, P.obj (A.obj c) = P.obj c)
    (hα : ∀ c, π.IsStronglyCocartesian (π.map (α.app c)) (α.app c)) :
    π.PreservesCartesianAlong (cornerLe (i := 0) (j := 0) (k := 1) (l := 0))
      (cornerLe (i := 0) (j := 0) (k := 0) (l := 1))
      (cornerLe (i := 1) (j := 0) (k := 1) (l := 1))
      (cornerLe (i := 0) (j := 1) (k := 1) (l := 1)) := by
  have := hfull 0
  have := hfull 1
  have := hfaithful 0
  have := hfaithful 1
  refine .of_exists fun c hc => ?_
  obtain ⟨y, ⟨i⟩⟩ := hsurj 1 0 c hc
  have hy := obj_eq_of_row_iso hJ i hc
  have h₀ : π.obj ((J 0).obj y) = squareCorner 0 0 := by rw [hJ, hy]
  obtain ⟨b, χ, hχ⟩ := hπ.exists_lift (cornerLe (i := 0) (j := 0) (k := 0) (l := 1)) h₀
  have hb := IsHomLift.codomain_eq π (cornerLe (i := 0) (j := 0) (k := 0) (l := 1)) χ
  obtain ⟨z, ⟨k⟩⟩ := hsurj 0 1 b hb
  have hz := obj_eq_of_row_iso hJ k hb
  have h₁ : π.obj ((J 0).obj z) = squareCorner 0 1 := by rw [hJ, hz]
  let g : y ⟶ z := (J 0).preimage (χ ≫ k.inv)
  have hg : π.IsStronglyCocartesian (π.map ((J 0).map g)) ((J 0).map g) := by
    have := isHomLift_of_isThin (𝟙 (squareCorner.{u} 0 1)) k.inv hb h₁
    have : π.IsStronglyCocartesian (𝟙 (squareCorner.{u} 0 1)) k.inv := inferInstance
    rw [show (J 0).map g = χ ≫ k.inv from map_preimage _ _]
    exact isStronglyCocartesian_of_isThin (f := cornerLe (i := 0) (j := 0) (k := 0) (l := 1) ≫ 𝟙 _)
      inferInstance _ rfl rfl
  have hg₁ : π.IsStronglyCocartesian (cornerLe (i := 1) (j := 0) (k := 1) (l := 1))
      (i.inv ≫ (J 1).map g) := by
    have := isStronglyCocartesian_row hJ hsurj
      (isStronglyCocartesian_of_isThin hg (cornerLe le_rfl (by rw [hy, hz]; decide)) (hJ 0 y)
        (hJ 0 z))
      (cornerLe le_rfl (by rw [hy, hz]; decide))
    have := isStronglyCocartesian_of_isThin this
      (cornerLe (i := 1) (j := 0) (k := 1) (l := 1)) (by rw [hJ, hy]) (by rw [hJ, hz])
    have := isHomLift_of_isThin (𝟙 (squareCorner.{u} 1 0)) i.inv hc (by rw [hJ, hy])
    have : π.IsStronglyCocartesian (𝟙 (squareCorner.{u} 1 0)) i.inv := inferInstance
    exact isStronglyCocartesian_of_isThin
      (f := 𝟙 _ ≫ cornerLe (i := 1) (j := 0) (k := 1) (l := 1)) inferInstance _ hc
      (by rw [hJ, hz])
  refine ⟨(J 0).obj (T.obj y), (J 0).obj (T.obj z), (J 1).obj z,
    rowCounit adj α y ≫ i.hom, (J 0).map (T.map g),
    i.inv ≫ (J 1).map g, rowCounit adj α z, ?_,
    isStronglyCocartesian_of_isThin (hTc g hg) _ (by rw [hJ, hT, hy]) (by rw [hJ, hT, hz]), hg₁, ?_,
    isCartesian_row_counit hJ hsurj adj hT α hA hα hz _⟩
  · have := isCartesian_row_counit hJ hsurj adj hT α hA hα hy
      (cornerLe (i := 0) (j := 0) (k := 1) (l := 0))
    have := isHomLift_of_isThin (𝟙 (squareCorner.{u} 1 0)) i.hom (by rw [hJ, hy]) hc
    infer_instance
  · simp only [map_comp_rowCounit, Category.assoc, i.hom_inv_id_assoc]

end InfinityCat

end
