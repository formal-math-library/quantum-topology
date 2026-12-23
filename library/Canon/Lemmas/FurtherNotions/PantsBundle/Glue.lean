/-
Surface bundles over a surface with boundary, glued from two products.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Surface bundles glued from two products

Let the compact surface `P` with boundary be covered by two open subsets `A` and `B`, and let `g` be
a family of diffeomorphisms of the closed surface `F` that is locally constant on `A ∩ B`.  Then
`A × F` and `B × F` are glued by `g` to a compact 4-manifold with boundary, a bundle over `P`.

## Main statements

* `Bundle.exists_trivialization_of_isOpenEmbedding`: a trivialisation from two open embeddings.
* `FurtherNotions.PantsBundle.exists_bundle`: the bundle, with its two trivialisations.
-/

open Set Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

noncomputable section

/-- An open embedding `j` of `X` in the total space, onto the part over `A`, and an open embedding
of `X` over it onto `A × F` give a trivialisation over `A`. -/
theorem Bundle.exists_trivialization_of_isOpenEmbedding {X Z B F : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace F] [Nonempty X] {p : Z → B}
    {j : X → Z} {k : X → B × F} (hj : IsOpenEmbedding j) (hk : IsOpenEmbedding k)
    (hp : ∀ x, (k x).1 = p (j x)) {A : Set B} (hA : IsOpen A) (hjA : range j = p ⁻¹' A)
    (hkA : range k = A ×ˢ univ) :
    ∃ e : Trivialization F p, e.baseSet = A ∧ ∀ x, e (j x) = k x := by
  let J := hj.toOpenPartialHomeomorph j
  let K := hk.toOpenPartialHomeomorph k
  have hJ (x : X) : J.symm (j x) = x := J.left_inv (mem_univ x)
  refine ⟨{ J.symm.trans K with
    baseSet := A
    open_baseSet := hA
    source_eq := ?_
    target_eq := ?_
    proj_toFun := ?_ }, rfl, fun x => ?_⟩
  · simp [J, K, ← hjA]
  · change (J.symm.trans K).target = _
    simp [J, K, ← hkA]
  · intro z hz
    obtain ⟨x, rfl⟩ : z ∈ range j := by simpa [J, K] using hz
    change (k (J.symm (j x))).1 = _
    rw [hJ, hp]
  · change k (J.symm (j x)) = k x
    rw [hJ]

namespace FurtherNotions.PantsBundle

variable {P F : Type} [TopologicalSpace P] [TopologicalSpace F]

/-- A point of the open subset `A` as a point of the open subset `B`, if it is one, and else `b`. -/
def move (A B : Opens P) (b : B) (x : A) : B :=
  open Classical in if h : (x : P) ∈ B then ⟨x, h⟩ else b

theorem coe_move {A B : Opens P} (b : B) {x : A} (h : (x : P) ∈ B) : (move A B b x : P) = x := by
  rw [move, dif_pos h]

theorem eventually_coe_move {A B : Opens P} (b : B) {x : A} (h : (x : P) ∈ B) :
    Subtype.val ∘ move A B b =ᶠ[𝓝 x] Subtype.val := by
  filter_upwards [(B.isOpen.preimage continuous_subtype_val).mem_nhds h] with y hy
  exact coe_move b hy

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The change from the coordinates over `A` to those over `B`: the fibre over `x` is turned by
`g x`. -/
def turn (A B : Opens P) (b : B) (g : P → F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (x : F × A) : F × B :=
  (g x.2 x.1, move A B b x.2)

theorem turn_eventuallyEq {A B : Opens P} (b : B) {g : P → F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} {x : F × A}
    (hg : ∀ᶠ y in 𝓝 (x.2 : P), g y = g x.2) :
    turn A B b g =ᶠ[𝓝 x] Prod.map (g x.2) (move A B b) := by
  filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.eventually hg]
    with y hy
  exact Prod.ext (congrArg (fun k : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F => k y.1) hy) rfl

variable [ChartedSpace (EuclideanHalfSpace 2) P]

theorem contMDiffAt_move {A B : Opens P} (b : B) {x : A} (h : (x : P) ∈ B) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (move A B b) x :=
  (ContMDiffAt.subtypeVal_comp_iff B _ x).1
    (contMDiff_subtype_val.contMDiffAt.congr_of_eventuallyEq (eventually_coe_move b h))

theorem contMDiffAt_turn {A B : Opens P} (b : B) {g : P → F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} {x : F × A}
    (hx : (x.2 : P) ∈ B) (hg : ∀ᶠ y in 𝓝 (x.2 : P), g y = g x.2) :
    ContMDiffAt ((𝓡 2).prod (𝓡∂ 2)) ((𝓡 2).prod (𝓡∂ 2)) ∞ (turn A B b g) x :=
  ((g x.2).contMDiff.contMDiffAt.prodMap' (contMDiffAt_move b hx)).congr_of_eventuallyEq
    (turn_eventuallyEq b hg)

/-- The gluing of the products over `A` and over `B` by a locally constant family of
diffeomorphisms of the fibre. -/
def gluing (A B : Opens P) (a : A) (b : B) (g : P → F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)
    (hg : ∀ x ∈ A, x ∈ B → ∀ᶠ y in 𝓝 x, g y = g x) : Manifold.OpenGluing (F × A) (F × B) where
  U := ⟨{x | (x.2 : P) ∈ B}, B.isOpen.preimage (continuous_subtype_val.comp continuous_snd)⟩
  V := ⟨{x | (x.2 : P) ∈ A}, A.isOpen.preimage (continuous_subtype_val.comp continuous_snd)⟩
  σ := turn A B b g
  τ := turn B A a fun x => (g x).symm
  σ_mem x hx := by
    change (move A B b x.2 : P) ∈ A
    rw [coe_move b hx]
    exact x.2.2
  τ_mem x hx := by
    change (move B A a x.2 : P) ∈ B
    rw [coe_move a hx]
    exact x.2.2
  τ_σ x hx := by
    have h : ((move A B b x.2 : B) : P) = x.2 := coe_move b hx
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [turn, h, Diffeomorph.symm_apply_apply]
    · exact (coe_move a (h.symm ▸ x.2.2)).trans h
  σ_τ x hx := by
    have h : ((move B A a x.2 : A) : P) = x.2 := coe_move a hx
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [turn, h, Diffeomorph.apply_symm_apply]
    · exact (coe_move b (h.symm ▸ x.2.2)).trans h
  continuousOn_σ x hx :=
    (contMDiffAt_turn b hx (hg _ x.2.2 hx)).continuousAt.continuousWithinAt
  continuousOn_τ x hx := (contMDiffAt_turn (g := fun x => (g x).symm) a hx
    ((hg _ hx x.2.2).mono fun y hy => by rw [hy])).continuousAt.continuousWithinAt

variable {A B : Opens P} {a : A} {b : B} {g : P → F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
  (hg : ∀ x ∈ A, x ∈ B → ∀ᶠ y in 𝓝 x, g y = g x)

theorem isSmooth_gluing : (gluing A B a b g hg).IsSmooth ((𝓡 2).prod (𝓡∂ 2)) ∞ :=
  ⟨fun x hx => contMDiffAt_turn b hx (hg _ x.2.2 hx),
    fun x hx => contMDiffAt_turn (g := fun x => (g x).symm) a hx
      ((hg _ hx x.2.2).mono fun y hy => by rw [hy])⟩

theorem t2Space_gluing [T2Space P] [T2Space F] : T2Space (gluing A B a b g hg).Space := by
  refine (gluing A B a b g hg).t2Space fun x y hx hy => ?_
  have hxy : (x.2 : P) ≠ y.2 := fun h => hx (show (x.2 : P) ∈ B from h ▸ y.2.2)
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hxy
  have hc (C : Opens P) : Continuous fun x : F × C => (x.2 : P) :=
    continuous_subtype_val.comp continuous_snd
  refine ⟨_, _, hu.preimage (hc A), hv.preimage (hc B), hxu, hyv, fun z hz hzU hzv => ?_⟩
  have h : ((move A B b z.2 : B) : P) ∈ v := hzv
  exact Set.disjoint_left.1 huv hz (show (z.2 : P) ∈ v from coe_move b hzU ▸ h)

theorem compactSpace_gluing [T2Space P] [CompactSpace P] [CompactSpace F]
    (hAB : ∀ x, x ∈ A ∨ x ∈ B) : CompactSpace (gluing A B a b g hg).Space := by
  obtain ⟨u, hu, hBu, huA⟩ := normal_exists_closure_subset (s := (B : Set P)ᶜ) (t := A)
    B.isOpen.isClosed_compl A.isOpen fun x hx => (hAB x).resolve_right hx
  have key (C : Opens P) (K : Set P) (hK : IsClosed K) (hKC : K ⊆ C) :
      IsCompact ((univ : Set F) ×ˢ ((Subtype.val : C → P) ⁻¹' K)) :=
    isCompact_univ.prod (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK.isCompact
      (by simpa using hKC))
  refine (gluing A B a b g hg).compactSpace (key A _ isClosed_closure huA)
    (key B uᶜ hu.isClosed_compl fun x hx => by_contra fun h => hx (hBu h)) (fun x => ?_) fun x => ?_
  · by_cases h : (x.2 : P) ∈ closure u
    · exact .inl ⟨mem_univ _, h⟩
    · have hB : (x.2 : P) ∈ B := by_contra fun h' => h (subset_closure (hBu h'))
      refine .inr ⟨hB, mem_univ _, ?_⟩
      change ((move A B b x.2 : B) : P) ∉ u
      rw [coe_move b hB]
      exact fun h' => h (subset_closure h')
  · by_cases h : (x.2 : P) ∈ u
    · have hA : (x.2 : P) ∈ A := huA (subset_closure h)
      refine .inr ⟨hA, mem_univ _, ?_⟩
      change ((move B A a x.2 : A) : P) ∈ closure u
      rw [coe_move a hA]
      exact subset_closure h
    · exact .inl ⟨mem_univ _, h⟩

/-- **A surface bundle glued from two products**: the compact oriented surface `P` with boundary is
covered by `A` and `B`, and the orientation preserving diffeomorphisms `g x` of the closed oriented
surface `F` are locally constant on `A ∩ B`.  Over `P` there is a compact oriented 4-manifold with
trivialisations `α` over `A` and `β` over `B`, changed by `g`; both are smooth, and in them the
orientation is that of the base followed by that of the fibre. -/
theorem exists_bundle [T2Space P] [CompactSpace P] [IsManifold (𝓡∂ 2) ∞ P] [T2Space F]
    [CompactSpace F] [Nonempty F] [IsManifold (𝓡 2) ∞ F] (oP : Manifold.Orientation (𝓡∂ 2) P)
    (oF : Manifold.Orientation (𝓡 2) F) (hA : (A : Set P).Nonempty) (hB : (B : Set P).Nonempty)
    (hAB : ∀ x, x ∈ A ∨ x ∈ B) (hg : ∀ x ∈ A, x ∈ B → ∀ᶠ y in 𝓝 x, g y = g x)
    (ho : ∀ x, oF.Preserves oF (g x)) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : CompactSpace E) (_ : T2Space E)
      (_ : ChartedSpace (EuclideanHalfSpace 4) E) (_ : IsManifold (𝓡∂ 4) ∞ E)
      (oE : Manifold.Orientation (𝓡∂ 4) E) (p : E → P) (α β : Trivialization F p),
      α.baseSet = A ∧ β.baseSet = B ∧
      (∀ z, p z ∈ A → p z ∈ B → (β z).2 = g (p z) (α z).2) ∧
      ∀ e : Trivialization F p, e = α ∨ e = β → ∀ z, p z ∈ e.baseSet →
        ContMDiffAt (𝓡∂ 4) ((𝓡∂ 2).prod (𝓡 2)) ∞ e z ∧ oE.PreservesAt (oP.prod oF) e z := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  let D := gluing A B ⟨a, ha⟩ ⟨b, hb⟩ g hg
  have hD : D.IsSmooth ((𝓡 2).prod (𝓡∂ 2)) ∞ := isSmooth_gluing hg
  have hD1 : D.IsSmooth ((𝓡 2).prod (𝓡∂ 2)) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun x hx => (hD.2 x hx).of_le (by simp)⟩
  have := t2Space_gluing (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hg
  have := compactSpace_gluing (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hg hAB
  have : IsManifold ((𝓡 2).prod (𝓡∂ 2)) ∞ D.Space := Manifold.OpenGluing.isManifold hD
  -- the orientation
  have hσ : ∀ x ∈ D.U, (oF.prod (oP.restrictOpens A)).PreservesAt (oF.prod (oP.restrictOpens B))
      D.σ x := by
    intro x hx
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_
      (turn_eventuallyEq _ (hg _ x.2.2 hx)).symm
    have hm := contMDiffAt_move (A := A) (⟨b, hb⟩ : B) hx
    refine Manifold.Orientation.PreservesAt.prodMap (ho _ _) ?_
      ((g x.2).mdifferentiable (by simp) _) (hm.mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val) (o'' := oP)
      (oP.restrictOpens_preserves B _)
      ((oP.restrictOpens_preserves A _).congr_of_eventuallyEq (eventually_coe_move _ hx).symm)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hm.mdifferentiableAt (by simp))
  obtain ⟨oS, hl, hr⟩ := Manifold.OpenGluing.exists_orientation hD1 _ _ hσ
  -- the projection
  let p : D.Space → P := D.desc (fun x => x.2) fun x => x.2
  have hp (x : F × A) : p (D.inl x) = x.2 := rfl
  have hp' (x : F × B) : p (D.inr x) = x.2 := D.desc_inr (fun x hx => (coe_move _ hx).symm) x
  have hk (C : Opens P) : IsOpenEmbedding fun x : F × C => ((x.2 : P), x.1) :=
    (Homeomorph.prodComm F P).isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap C.isOpenEmbedding')
  have hkr (C : Opens P) : range (fun x : F × C => ((x.2 : P), x.1)) = (C : Set P) ×ˢ univ := by
    ext ⟨x, y⟩
    simp
  have : Nonempty A := ⟨⟨a, ha⟩⟩
  have : Nonempty B := ⟨⟨b, hb⟩⟩
  have hlA : range D.inl = p ⁻¹' A := by
    refine subset_antisymm (range_subset_iff.2 fun x => x.2.2) fun z hz => ?_
    obtain ⟨x | x, rfl⟩ := D.surjective_proj z
    · exact mem_range_self x
    · have hx : x ∈ D.V := (hp' x ▸ hz : (x.2 : P) ∈ A)
      exact ⟨_, (D.inr_of_mem hx).symm⟩
  have hrB : range D.inr = p ⁻¹' B := by
    refine subset_antisymm (range_subset_iff.2 fun x => ?_) fun z hz => ?_
    · rw [mem_preimage, hp']
      exact x.2.2
    obtain ⟨x | x, rfl⟩ := D.surjective_proj z
    · exact ⟨_, D.inr_σ (show x ∈ D.U from hz)⟩
    · exact mem_range_self x
  -- the trivialisations
  obtain ⟨α, hα, hαl⟩ := Bundle.exists_trivialization_of_isOpenEmbedding D.isOpenEmbedding_inl
    (hk A) (p := p) (fun x => (hp x).symm) A.isOpen hlA (hkr A)
  obtain ⟨β, hβ, hβr⟩ := Bundle.exists_trivialization_of_isOpenEmbedding D.isOpenEmbedding_inr
    (hk B) (p := p) (fun x => (hp' x).symm) B.isOpen hrB (hkr B)
  have hαβ (z : D.Space) (hA : p z ∈ A) (hB : p z ∈ B) : (β z).2 = g (p z) (α z).2 := by
    obtain ⟨x, rfl⟩ : z ∈ range D.inl := hlA ▸ hA
    have h : β (D.inl x) = _ := D.inr_σ (x := x) hB ▸ hβr (D.σ x)
    rw [hαl, h]
    rfl
  have key {C : Opens P} {i : F × C → D.Space} (hi : ∀ x, IsLocalDiffeomorphAt
      ((𝓡 2).prod (𝓡∂ 2)) ((𝓡 2).prod (𝓡∂ 2)) ∞ i x)
      (hio : (oF.prod (oP.restrictOpens C)).Preserves oS i) {e : Trivialization F p}
      (he : ∀ x, e (i x) = ((x.2 : P), x.1)) (x : F × C) :
      ContMDiffAt ((𝓡 2).prod (𝓡∂ 2)) ((𝓡∂ 2).prod (𝓡 2)) ∞ e (i x) ∧
        oS.PreservesAt (oP.prod oF) e (i x) := by
    have h1 : e ∘ i = Prod.swap ∘ Prod.map id Subtype.val := funext he
    have h2 : ContMDiff ((𝓡 2).prod (𝓡∂ 2)) ((𝓡∂ 2).prod (𝓡 2)) ∞ (e ∘ i) :=
      h1 ▸ (contMDiff_snd.prodMk contMDiff_fst).comp (contMDiff_id.prodMap contMDiff_subtype_val)
    have h3 := (hi x).contMDiffAt_comp_iff.1 h2.contMDiffAt
    refine ⟨h3, Manifold.Orientation.PreservesAt.of_comp_right (hio x) ?_
      (h3.mdifferentiableAt (by simp)) ((hi x).contMDiffAt.mdifferentiableAt (by simp))⟩
    rw [h1]
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_prod_swap_of_even oF oP (by simp; decide) _)
      ((oF.preservesAt_id _).prodMap (oP.restrictOpens_preserves C _) mdifferentiableAt_id
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero))
      ((contMDiff_snd.prodMk contMDiff_fst : ContMDiff ((𝓡 2).prod (𝓡∂ 2)) ((𝓡∂ 2).prod (𝓡 2)) 1
        (Prod.swap : F × P → P × F)).mdifferentiableAt one_ne_zero)
      ((contMDiff_id.prodMap (contMDiff_subtype_val (n := 1))).mdifferentiableAt one_ne_zero)
  have hαβo (e : Trivialization F p) (he : e = α ∨ e = β) (z : D.Space) (hz : p z ∈ e.baseSet) :
      ContMDiffAt ((𝓡 2).prod (𝓡∂ 2)) ((𝓡∂ 2).prod (𝓡 2)) ∞ e z ∧
        oS.PreservesAt (oP.prod oF) e z := by
    obtain rfl | rfl := he
    · obtain ⟨x, rfl⟩ : z ∈ range D.inl := hlA ▸ (hα ▸ hz : p z ∈ (A : Set P))
      exact key (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD) hl hαl x
    · obtain ⟨x, rfl⟩ : z ∈ range D.inr := hrB ▸ (hβ ▸ hz : p z ∈ (B : Set P))
      exact key (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD) hr hβr x
  -- the charts in the half-space
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := (Equiv.sumComm _ _).trans finSumFinEquiv
  have he : e (Sum.inr 0) = 0 := rfl
  let Φ := (Manifold.EuclideanProdOverHalfSpace.diffeomorph e he D.Space ∞).symm
  have hΦ (c : D.Space → P × F) (z : D.Space)
      (h : ContMDiffAt ((𝓡 2).prod (𝓡∂ 2)) ((𝓡∂ 2).prod (𝓡 2)) ∞ c z ∧
        oS.PreservesAt (oP.prod oF) c z) : ContMDiffAt (𝓡∂ 4) ((𝓡∂ 2).prod (𝓡 2)) ∞ (c ∘ Φ) z ∧
      (Manifold.EuclideanProdOverHalfSpace.orientation e he oS).PreservesAt (oP.prod oF)
        (c ∘ Φ) z :=
    ⟨ContMDiffAt.comp (f := Φ) (g := c) z h.1 Φ.contMDiff.contMDiffAt,
      (Manifold.ModelChange.preservesAt_comp_equiv_symm_iff _ _
        (h.1.mdifferentiableAt (by simp))).2 h.2⟩
  exact ⟨Manifold.EuclideanProdOverHalfSpace e he D.Space, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    Manifold.EuclideanProdOverHalfSpace.orientation e he oS, p, α, β, hα, hβ, hαβ,
    fun k hk z hz => hΦ _ z (hαβo k hk z hz)⟩

end FurtherNotions.PantsBundle
