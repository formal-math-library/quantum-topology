import Canon.Lemmas.LatticeConjectures.Modular.Decomposition

/-!
# Natural families of morphisms at a vertex

Strings with total object `Z` stand on the left of each edge at a trivalent vertex. At a splitting
vertex they are pushed into the vertex by a morphism `Zr ⊗ (A ⊗ B) ⟶ (Z₁ ⊗ A) ⊗ (Z₂ ⊗ B)` for
the labels `A`, `B` of the two legs, natural in both; at a fusion vertex by a morphism in the
other direction. On a basis vector of the vertex this gives a matrix between the junctions of the
root and the new states with the junctions of the legs, the kernel of the family. Two layers of
strings make one, with the junctions fused pairwise.

## Main definitions

* `LatticeConjectures.SplitFamily`, `LatticeConjectures.FuseFamily`: the natural families, with
  their composites.
* `LatticeConjectures.VertexKernel`: the matrices, with `SplitFamily.kernel`, `FuseFamily.kernel`.
* `LatticeConjectures.junctionGauge`: two junctions on an edge against one.
* `LatticeConjectures.composeKernel`: two layers as one.

## Main results

* `LatticeConjectures.SplitFamily.kernel_comp`, `LatticeConjectures.FuseFamily.kernel_comp`: the
  kernel of a composite is the composite of the kernels.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A morphism out of a simple object is the combination of the summands given by its row. -/
theorem hom_eq_sum_component {a : M} {W : T.Obj} (f : simpleObj T a ⟶ W) :
    f = ∑ k : W.carrier a, f a (gen T a) k • component k := by
  refine simpleObj_hom_ext fun j => ?_
  rw [Obj.sum_apply, Matrix.sum_apply]
  refine Eq.symm ((Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)).trans ?_)
  · rw [Obj.smul_apply, Matrix.smul_apply, smul_eq_mul]
    exact mul_eq_zero_of_right _ ((ofRow_apply a _ j).trans (if_neg hk.symm))
  · rw [Obj.smul_apply, Matrix.smul_apply, smul_eq_mul]
    exact (congrArg (_ * ·) ((ofRow_apply a _ j).trans (if_pos rfl))).trans (mul_one _)

/-- A summand of a product is a splitting followed by summands of the factors. -/
theorem component_tensor {X Y : T.Obj} {a b u : M} (x : X.carrier a) (y : Y.carrier b)
    (i : T.V a b u) :
    component (X := tensor X Y) ⟨(a, b), (x, y), i⟩ =
      splitting i ≫ (component x ⊗ₘ component y) := by
  refine simpleObj_hom_ext fun j => ?_
  refine Eq.trans (ofRow_apply u _ j) (Eq.trans ?_ (splitting_comp_apply i _ j).symm)
  obtain ⟨⟨a', b'⟩, ⟨x', y'⟩, i'⟩ := j
  by_cases h : (a, b) = (a', b')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine Eq.trans ?_ (tensorMap_apply_self (component x) (component y) _ _ i x' y' i').symm
    change _ = if i = i' then basisRow x x' * basisRow y y' else 0
    unfold basisRow
    by_cases hk : x' = x ∧ y' = y ∧ i' = i
    · obtain ⟨rfl, rfl, rfl⟩ := hk
      rw [if_pos rfl, if_pos rfl, if_pos rfl, one_mul]
      exact if_pos rfl
    · refine (if_neg fun h => hk ?_).trans ?_
      · obtain ⟨h1, h2⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
        exact ⟨(Prod.mk.inj h1).1, (Prod.mk.inj h1).2, h2⟩
      · split_ifs <;> simp_all
  · refine Eq.trans ?_ (tensorMap_apply_ne (component x) (component y) h _ _).symm
    exact if_neg fun h' => h (congrArg Sigma.fst h').symm

/-- The strings at a splitting vertex pushed into it, for all labels of the legs. -/
structure SplitFamily (Zr Z₁ Z₂ : T.Obj) : Type (u + 1) where
  /-- The morphism at given labels of the legs. -/
  app : ∀ A B : T.Obj, Zr ⊗ (A ⊗ B) ⟶ (Z₁ ⊗ A) ⊗ (Z₂ ⊗ B)
  naturality : ∀ {A A' B B' : T.Obj} (f : A ⟶ A') (g : B ⟶ B'),
    Zr ◁ (f ⊗ₘ g) ≫ app A' B' = app A B ≫ ((Z₁ ◁ f) ⊗ₘ (Z₂ ◁ g))

/-- The strings at a fusion vertex pushed into it, for all labels of the legs. -/
structure FuseFamily (Zr Z₁ Z₂ : T.Obj) : Type (u + 1) where
  /-- The morphism at given labels of the legs. -/
  app : ∀ A B : T.Obj, (Z₁ ⊗ A) ⊗ (Z₂ ⊗ B) ⟶ Zr ⊗ (A ⊗ B)
  naturality : ∀ {A A' B B' : T.Obj} (f : A ⟶ A') (g : B ⟶ B'),
    ((Z₁ ◁ f) ⊗ₘ (Z₂ ◁ g)) ≫ app A' B' = app A B ≫ Zr ◁ (f ⊗ₘ g)

variable (T) in
/-- For each basis vector of a vertex a matrix between the junctions of the root and the new
states with the junctions of the legs. -/
abbrev VertexKernel (Zr Z₁ Z₂ : T.Obj) : Type u :=
  ∀ a b c, T.V a b c → ∀ u, Matrix ((Zr ⊗ simpleObj T c).carrier u)
    (((Z₁ ⊗ simpleObj T a) ⊗ (Z₂ ⊗ simpleObj T b)).carrier u) ℂ

variable {Xr X₁ X₂ Yr Y₁ Y₂ : T.Obj}

/-- The kernel of a family at a splitting vertex. -/
noncomputable def SplitFamily.kernel (ν : SplitFamily Xr X₁ X₂) : VertexKernel T Xr X₁ X₂ :=
  fun a b _ ψ u => (Xr ◁ splitting ψ ≫ ν.app (simpleObj T a) (simpleObj T b)) u

/-- The kernel of a family at a fusion vertex. -/
noncomputable def FuseFamily.kernel (ν : FuseFamily Xr X₁ X₂) : VertexKernel T Xr X₁ X₂ :=
  fun a b _ ψ u =>
    ((ν.app (simpleObj T a) (simpleObj T b) ≫ Xr ◁ adjointHom (splitting ψ)) u).transpose

/-- Two layers of strings at a splitting vertex: `μ` is pushed in first. -/
noncomputable def SplitFamily.comp (ν : SplitFamily Xr X₁ X₂) (μ : SplitFamily Yr Y₁ Y₂) :
    SplitFamily (Xr ⊗ Yr) (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) where
  app A B := (α_ Xr Yr (A ⊗ B)).hom ≫ Xr ◁ μ.app A B ≫ ν.app (Y₁ ⊗ A) (Y₂ ⊗ B) ≫
    ((α_ X₁ Y₁ A).inv ⊗ₘ (α_ X₂ Y₂ B).inv)
  naturality {A A' B B'} f g := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, μ.naturality,
      whiskerLeft_comp_assoc, reassoc_of% ν.naturality (Y₁ ◁ f) (Y₂ ◁ g)]
    simp only [Category.assoc, tensorHom_comp_tensorHom, associator_inv_naturality_right]

/-- Two layers of strings at a fusion vertex: `μ` is pushed in first. -/
noncomputable def FuseFamily.comp (ν : FuseFamily Xr X₁ X₂) (μ : FuseFamily Yr Y₁ Y₂) :
    FuseFamily (Xr ⊗ Yr) (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) where
  app A B := ((α_ X₁ Y₁ A).hom ⊗ₘ (α_ X₂ Y₂ B).hom) ≫ ν.app (Y₁ ⊗ A) (Y₂ ⊗ B) ≫
    Xr ◁ μ.app A B ≫ (α_ Xr Yr (A ⊗ B)).inv
  naturality {A A' B B'} f g := by
    rw [tensorHom_comp_tensorHom_assoc, associator_naturality_right, associator_naturality_right,
      ← tensorHom_comp_tensorHom_assoc, reassoc_of% ν.naturality (Y₁ ◁ f) (Y₂ ◁ g),
      ← whiskerLeft_comp_assoc, μ.naturality, whiskerLeft_comp_assoc,
      associator_inv_naturality_right]
    simp only [Category.assoc]

/-- Two junctions on an edge as one morphism, the first one outer. -/
noncomputable def pairJunction {X Y : T.Obj} {a'' a' a : M}
    (j' : (X ⊗ simpleObj T a').carrier a'') (j : (Y ⊗ simpleObj T a).carrier a') :
    simpleObj T a'' ⟶ (X ⊗ Y) ⊗ simpleObj T a :=
  component j' ≫ X ◁ component j ≫ (α_ X Y (simpleObj T a)).inv

/-- The coefficient of one junction in two, at the tail of their edge (`out`), or its conjugate at
the head. -/
noncomputable def junctionGauge (out : Bool) {X Y : T.Obj} {a'' a' a : M}
    (k : ((X ⊗ Y) ⊗ simpleObj T a).carrier a'') (j' : (X ⊗ simpleObj T a').carrier a'')
    (j : (Y ⊗ simpleObj T a).carrier a') : ℂ :=
  bif out then pairJunction j' j a'' (gen T a'') k
  else star (pairJunction j' j a'' (gen T a'') k)

/-- One junction as the combination of pairs. -/
theorem component_eq_sum_pairJunction {X Y : T.Obj} {a'' a : M}
    (k : ((X ⊗ Y) ⊗ simpleObj T a).carrier a'') :
    component k = ∑ a', ∑ j' : (X ⊗ simpleObj T a').carrier a'',
      ∑ j : (Y ⊗ simpleObj T a).carrier a', junctionGauge false k j' j • pairJunction j' j := by
  have hα : adjointHom (α_ X Y (simpleObj T a)).inv = (α_ X Y (simpleObj T a)).hom :=
    IsUnitaryIso.symm (isUnitaryIso_associator X Y (simpleObj T a))
  -- insert the summands of the two factors
  have h : component k = component k ≫ (α_ X Y (simpleObj T a)).hom ≫
      X ◁ (∑ a', ∑ j : (Y ⊗ simpleObj T a).carrier a', coordinate j ≫ component j) ≫
        (α_ X Y (simpleObj T a)).inv := by
    rw [sum_coordinate_comp_component]
    simp
  conv_lhs => rw [h]
  simp only [whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum, whiskerLeft_comp,
    Category.assoc]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Category.assoc (α_ X Y _).hom, ← Category.assoc (component k)]
  conv_lhs => rw [hom_eq_sum_component (component k ≫ (α_ X Y _).hom ≫ X ◁ coordinate j)]
  simp only [Preadditive.sum_comp, Linear.smul_comp]
  refine Finset.sum_congr rfl fun j' _ => congrArg (· • _) ?_
  have hadj : component k ≫ (α_ X Y (simpleObj T a)).hom ≫ X ◁ coordinate j ≫ coordinate j' =
      component k ≫ adjointHom (pairJunction j' j) := by
    simp only [pairJunction, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_component, hα,
      Category.assoc]
  have hrow : ∀ {W : T.Obj} (f : simpleObj T a'' ⟶ W) (x : W.carrier a''),
      (f ≫ coordinate x) a'' (gen T a'') (gen T a'') = f a'' (gen T a'') x := by
    intro W f x
    conv_lhs => rw [hom_eq_sum_component f]
    simp only [Preadditive.sum_comp, Linear.smul_comp, component_comp_coordinate, ite_smul,
      one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (congrArg (_ * ·) (Matrix.one_apply_eq _)).trans (mul_one _)
  refine (hrow (component k ≫ (α_ X Y _).hom ≫ X ◁ coordinate j) j').symm.trans ?_
  rw [Category.assoc, Category.assoc, hadj, component_comp_apply]
  rfl

/-- Two layers as one, the first kernel the later one; `out` says whether the root leaves. -/
noncomputable def composeKernel (out : Bool) (K' : VertexKernel T Xr X₁ X₂)
    (K : VertexKernel T Yr Y₁ Y₂) : VertexKernel T (Xr ⊗ Yr) (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) :=
  fun a b c ψ u kr col => ∑ c', ∑ jr' : (Xr ⊗ simpleObj T c').carrier u,
    ∑ jr : (Yr ⊗ simpleObj T c).carrier c',
    ∑ t : ((Y₁ ⊗ simpleObj T a) ⊗ (Y₂ ⊗ simpleObj T b)).carrier c',
    ∑ j₁' : (X₁ ⊗ simpleObj T t.1.1).carrier col.1.1,
    ∑ j₂' : (X₂ ⊗ simpleObj T t.1.2).carrier col.1.2,
      junctionGauge out kr jr' jr * junctionGauge (!out) col.2.1.1 j₁' t.2.1.1 *
        junctionGauge (!out) col.2.1.2 j₂' t.2.1.2 *
        (K' t.1.1 t.1.2 c' t.2.2 u jr' ⟨col.1, (j₁', j₂'), col.2.2⟩ * K a b c ψ c' jr t)

/-- An entry of a combination of summands is its coefficient. -/
theorem sum_smul_component_apply {a : M} {W : T.Obj} (f : W.carrier a → ℂ) (j : W.carrier a) :
    (∑ k, f k • component k) a (gen T a) j = f j := by
  rw [Obj.sum_apply, Matrix.sum_apply]
  refine (Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)).trans ?_
  · rw [Obj.smul_apply, Matrix.smul_apply, smul_eq_mul]
    exact mul_eq_zero_of_right _ ((ofRow_apply a _ j).trans (if_neg hk.symm))
  · rw [Obj.smul_apply, Matrix.smul_apply, smul_eq_mul]
    exact (congrArg (_ * ·) ((ofRow_apply a _ j).trans (if_pos rfl))).trans (mul_one _)

/-- The kernel at a splitting vertex, as the expansion of a junction pushed into the vertex. -/
theorem SplitFamily.component_comp (ν : SplitFamily Xr X₁ X₂) {a b c u : M} (ψ : T.V a b c)
    (kr : (Xr ⊗ simpleObj T c).carrier u) :
    component kr ≫ Xr ◁ splitting ψ ≫ ν.app (simpleObj T a) (simpleObj T b) =
      ∑ col, ν.kernel a b c ψ u kr col • component col := by
  refine simpleObj_hom_ext fun j => ?_
  rw [component_comp_apply, sum_smul_component_apply]
  rfl

/-- The entries of a sum of morphisms are the sums of the entries. -/
theorem hom_sum_apply {ι : Type*} (s : Finset ι) {X Y : T.Obj} (f : ι → (X ⟶ Y)) (a : M)
    (i : X.carrier a) (j : Y.carrier a) : (∑ k ∈ s, f k) a i j = ∑ k ∈ s, f k a i j := by
  rw [Obj.sum_apply, Matrix.sum_apply]

/-- The entries of a multiple of a morphism are the multiples of the entries. -/
theorem hom_smul_apply {X Y : T.Obj} (r : ℂ) (f : X ⟶ Y) (a : M) (i : X.carrier a)
    (j : Y.carrier a) : (r • f) a i j = r * f a i j :=
  rfl

/-- A splitting followed by two morphisms out of simple objects, within its labels. -/
theorem splitting_tensorHom_apply_self {X Y : T.Obj} {a b u : M} (i : T.V a b u)
    (f : simpleObj T a ⟶ X) (g : simpleObj T b ⟶ Y) (x : X.carrier a) (y : Y.carrier b)
    (i' : T.V a b u) :
    (splitting i ≫ (f ⊗ₘ g)) u (gen T u) ⟨(a, b), (x, y), i'⟩ =
      if i = i' then f a (gen T a) x * g b (gen T b) y else 0 :=
  (splitting_comp_apply i (f ⊗ₘ g) _).trans (tensorMap_apply_self f g _ _ i x y i')

/-- A splitting followed by two morphisms out of simple objects, at other labels. -/
theorem splitting_tensorHom_apply_ne {X Y : T.Obj} {a b a' b' u : M} (h : (a, b) ≠ (a', b'))
    (i : T.V a b u) (f : simpleObj T a ⟶ X) (g : simpleObj T b ⟶ Y) (x : X.carrier a')
    (y : Y.carrier b') (i' : T.V a' b' u) :
    (splitting i ≫ (f ⊗ₘ g)) u (gen T u) ⟨(a', b'), (x, y), i'⟩ = 0 :=
  (splitting_comp_apply i (f ⊗ₘ g) _).trans (tensorMap_apply_ne f g h _ _)

/-- A sum over the splittings into two objects collapses at an entry. -/
theorem sum_splitting_tensorHom_apply {X Y X' Y' : T.Obj} {a'' b'' u : M} (x : X'.carrier a'')
    (y : Y'.carrier b'') (i : T.V a'' b'' u) (K : (tensor X Y).carrier u → ℂ)
    (f : ∀ a, X.carrier a → (simpleObj T a ⟶ X')) (g : ∀ b, Y.carrier b → (simpleObj T b ⟶ Y')) :
    (∑ t : (tensor X Y).carrier u,
        K t • (splitting t.2.2 ≫ (f _ t.2.1.1 ⊗ₘ g _ t.2.1.2))) u (gen T u)
          ⟨(a'', b''), (x, y), i⟩ =
      ∑ j : X.carrier a'', ∑ j' : Y.carrier b'',
        f a'' j a'' (gen T a'') x * g b'' j' b'' (gen T b'') y *
          K ⟨(a'', b''), (j, j'), i⟩ := by
  refine (hom_sum_apply _ _ _ _ _).trans
    ((Fintype.sum_sigma _).trans ((Finset.sum_eq_single (a'', b'') ?_ (by simp)).trans ?_))
  · rintro ⟨a, b⟩ _ h
    refine Finset.sum_eq_zero ?_
    rintro ⟨⟨j, j'⟩, i'⟩ _
    exact (hom_smul_apply _ _ _ _ _).trans
      (mul_eq_zero_of_right _ (splitting_tensorHom_apply_ne h i' _ _ x y i))
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    refine (Finset.sum_eq_single i (fun i' _ hi => ?_) (by simp)).trans ?_
    · exact (hom_smul_apply _ _ _ _ _).trans (mul_eq_zero_of_right _
        ((splitting_tensorHom_apply_self i' _ _ x y i).trans (if_neg hi)))
    · exact (hom_smul_apply _ _ _ _ _).trans ((congrArg (_ * ·)
        ((splitting_tensorHom_apply_self i _ _ x y i).trans (if_pos rfl))).trans (mul_comm _ _))

/-- **The kernel of a composite at a splitting vertex.** -/
theorem SplitFamily.kernel_comp (ν : SplitFamily Xr X₁ X₂) (μ : SplitFamily Yr Y₁ Y₂) :
    (ν.comp μ).kernel = composeKernel false ν.kernel μ.kernel := by
  funext a b c ψ u
  ext kr col
  obtain ⟨⟨a'', b''⟩, ⟨k₁, k₂⟩, ψ''⟩ := col
  -- the junction pushed into the two layers
  have hexp : component kr ≫ (Xr ⊗ Yr) ◁ splitting ψ ≫
        (ν.comp μ).app (simpleObj T a) (simpleObj T b) =
      ∑ c', ∑ jr' : (Xr ⊗ simpleObj T c').carrier u, ∑ jr : (Yr ⊗ simpleObj T c).carrier c',
        junctionGauge false kr jr' jr •
          ∑ t : ((Y₁ ⊗ simpleObj T a) ⊗ (Y₂ ⊗ simpleObj T b)).carrier c',
            μ.kernel a b c ψ c' jr t •
              ∑ t'' : ((X₁ ⊗ simpleObj T t.1.1) ⊗ (X₂ ⊗ simpleObj T t.1.2)).carrier u,
                ν.kernel t.1.1 t.1.2 c' t.2.2 u jr' t'' •
                  (splitting t''.2.2 ≫
                    (pairJunction t''.2.1.1 t.2.1.1 ⊗ₘ pairJunction t''.2.1.2 t.2.1.2)) := by
    conv_lhs => rw [component_eq_sum_pairJunction kr]
    simp only [Preadditive.sum_comp, Linear.smul_comp, pairJunction, Category.assoc,
      SplitFamily.comp, associator_naturality_right_assoc, Iso.inv_hom_id_assoc]
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun jr' _ =>
      Finset.sum_congr rfl fun jr _ => congrArg (_ • ·) ?_
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc, μ.component_comp]
    simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
      Linear.smul_comp, Preadditive.comp_sum, Linear.comp_smul]
    refine Finset.sum_congr rfl fun t _ => congrArg (_ • ·) ?_
    obtain ⟨⟨a', b'⟩, ⟨j₁, j₂⟩, ψ'⟩ := t
    rw [component_tensor, whiskerLeft_comp_assoc,
      reassoc_of% ν.naturality (component j₁) (component j₂), reassoc_of% ν.component_comp ψ' jr']
    simp only [Preadditive.sum_comp, Linear.smul_comp]
    refine Finset.sum_congr rfl fun t'' _ => congrArg (_ • ·) ?_
    obtain ⟨⟨a₁, b₁⟩, ⟨l₁, l₂⟩, ψ₁⟩ := t''
    rw [component_tensor]
    simp only [Category.assoc, tensorHom_comp_tensorHom]
  refine (component_comp_apply kr ((Xr ⊗ Yr) ◁ splitting ψ ≫
    (ν.comp μ).app (simpleObj T a) (simpleObj T b))
      (⟨(a'', b''), (k₁, k₂), ψ''⟩)).symm.trans ?_
  rw [hexp]
  simp only [composeKernel]
  refine (hom_sum_apply _ _ _ _ _).trans (Finset.sum_congr rfl fun c' _ => ?_)
  refine (hom_sum_apply _ _ _ _ _).trans (Finset.sum_congr rfl fun jr' _ => ?_)
  refine (hom_sum_apply _ _ _ _ _).trans (Finset.sum_congr rfl fun jr _ => ?_)
  refine ((hom_smul_apply _ _ _ _ _).trans (congrArg (_ * ·) (hom_sum_apply _ _ _ _ _))).trans
    ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun t _ => ?_))
  refine (congrArg (_ * ·) ((hom_smul_apply _ _ _ _ _).trans (congrArg (_ * ·)
    (sum_splitting_tensorHom_apply (X := X₁ ⊗ simpleObj T t.1.1) (Y := X₂ ⊗ simpleObj T t.1.2)
      k₁ k₂ ψ'' (fun t'' => ν.kernel t.1.1 t.1.2 c' t.2.2 u jr' t'')
      (fun _ l => pairJunction l t.2.1.1) (fun _ l => pairJunction l t.2.1.2))))).trans ?_
  simp only [Finset.mul_sum, Bool.not_false]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  change _ = junctionGauge false kr jr' jr * pairJunction j t.2.1.1 a'' (gen T a'') k₁ *
    pairJunction j' t.2.1.2 b'' (gen T b'') k₂ * _
  ring

/-- The adjoint of a family at a fusion vertex is a family at a splitting vertex. -/
noncomputable def FuseFamily.adjoint (ν : FuseFamily Xr X₁ X₂) : SplitFamily Xr X₁ X₂ where
  app A B := adjointHom (ν.app A B)
  naturality {A A' B B'} f g := by
    have hT : ∀ {P Q P' Q' : T.Obj} (k : P ⟶ Q) (l : P' ⟶ Q'),
        adjointHom (k ⊗ₘ l) = adjointHom k ⊗ₘ adjointHom l := adjointHom_tensorMap
    have h := congrArg adjointHom (ν.naturality (adjointHom f) (adjointHom g))
    simp only [adjointHom_comp, hT, adjointHom_whiskerLeft, adjointHom_adjointHom] at h
    exact h.symm

/-- The kernel at a fusion vertex is the conjugate of that of the adjoint family. -/
theorem FuseFamily.kernel_eq_star (ν : FuseFamily Xr X₁ X₂) (a b c : M) (ψ : T.V a b c) (u : M)
    (kr : (Xr ⊗ simpleObj T c).carrier u)
    (col : ((X₁ ⊗ simpleObj T a) ⊗ (X₂ ⊗ simpleObj T b)).carrier u) :
    ν.kernel a b c ψ u kr col = star (ν.adjoint.kernel a b c ψ u kr col) := by
  have h : Xr ◁ splitting ψ ≫ ν.adjoint.app (simpleObj T a) (simpleObj T b) =
      adjointHom (ν.app (simpleObj T a) (simpleObj T b) ≫ Xr ◁ adjointHom (splitting ψ)) := by
    rw [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_adjointHom]
    rfl
  simp only [SplitFamily.kernel, h]
  exact (star_star _).symm

/-- The adjoint of a composite at a fusion vertex is the composite of the adjoints. -/
theorem FuseFamily.adjoint_comp (ν : FuseFamily Xr X₁ X₂) (μ : FuseFamily Yr Y₁ Y₂) :
    (ν.comp μ).adjoint = ν.adjoint.comp μ.adjoint := by
  have hinv : ∀ P Q R : T.Obj, adjointHom (α_ P Q R).inv = (α_ P Q R).hom :=
    fun P Q R => IsUnitaryIso.symm (isUnitaryIso_associator P Q R)
  have hT : ∀ {P Q P' Q' : T.Obj} (k : P ⟶ Q) (l : P' ⟶ Q'),
      adjointHom (k ⊗ₘ l) = adjointHom k ⊗ₘ adjointHom l := adjointHom_tensorMap
  have happ : (ν.comp μ).adjoint.app = (ν.adjoint.comp μ.adjoint).app := by
    funext A B
    simp only [FuseFamily.adjoint, FuseFamily.comp, SplitFamily.comp, adjointHom_comp, hT, hinv,
      adjointHom_whiskerLeft, Category.assoc]
    rw [isUnitaryIso_associator X₁ Y₁ A, isUnitaryIso_associator X₂ Y₂ B]
  generalize (ν.comp μ).adjoint = F, ν.adjoint.comp μ.adjoint = G at happ
  cases F
  cases G
  subst happ
  rfl

/-- Conjugation exchanges the two forms of a composite of kernels. -/
theorem star_composeKernel (K' : VertexKernel T Xr X₁ X₂) (K : VertexKernel T Yr Y₁ Y₂)
    (a b c : M) (ψ : T.V a b c) (u : M) (kr : ((Xr ⊗ Yr) ⊗ simpleObj T c).carrier u)
    (col : (((X₁ ⊗ Y₁) ⊗ simpleObj T a) ⊗ ((X₂ ⊗ Y₂) ⊗ simpleObj T b)).carrier u) :
    star (composeKernel false K' K a b c ψ u kr col) =
      composeKernel true (fun a b c ψ u => (K' a b c ψ u).map star)
        (fun a b c ψ u => (K a b c ψ u).map star) a b c ψ u kr col := by
  simp only [composeKernel, star_sum, star_mul', junctionGauge, Bool.not_false, Bool.not_true,
    cond_true, cond_false, star_star]
  rfl

/-- **The kernel of a composite at a fusion vertex.** -/
theorem FuseFamily.kernel_comp (ν : FuseFamily Xr X₁ X₂) (μ : FuseFamily Yr Y₁ Y₂) :
    (ν.comp μ).kernel = composeKernel true ν.kernel μ.kernel := by
  have hstar : ∀ {Zr Z₁ Z₂ : T.Obj} (ρ : FuseFamily Zr Z₁ Z₂),
      (fun a b c ψ u => (ρ.adjoint.kernel a b c ψ u).map star) = ρ.kernel :=
    fun ρ => funext fun a => funext fun b => funext fun c => funext fun ψ => funext fun u =>
      Matrix.ext fun kr col => (ρ.kernel_eq_star a b c ψ u kr col).symm
  funext a b c ψ u
  ext kr col
  rw [← hstar ν, ← hstar μ, ← star_composeKernel, ← SplitFamily.kernel_comp,
    ← FuseFamily.adjoint_comp]
  exact FuseFamily.kernel_eq_star _ _ _ _ _ _ _ _

end LatticeConjectures
