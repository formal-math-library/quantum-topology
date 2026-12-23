import Canon.AlgebraicTopology.Manifold.Orientation
import Canon.Lemmas.SingularHomology.MayerVietoris
import Canon.Lemmas.SingularHomology.NormalizedRelative
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# The relative Mayer–Vietoris sequence on normalized singular chains

For two subsets `K₁`, `K₂` of a space `X` the sequence of quotients of normalized singular chain
complexes

`0 → C(X)/C(X − K₁ ∪ K₂) → C(X)/C(X − K₁) ⊕ C(X)/C(X − K₂) → C(X)/(C(X − K₁) + C(X − K₂)) → 0`

is exact, and for closed `K₁`, `K₂` the last quotient computes the homology of the pair
`(X, X − K₁ ∩ K₂)`.
-/

universe w v u

open CategoryTheory Limits

namespace Published2.RelativeMayerVietoris

section Extend

variable {C : Type*} [Category C] [Abelian C] {ι ι' : Type*} {c : ComplexShape ι}
  {c' : ComplexShape ι'} (e : c.Embedding c')

/-- Extending the degrees of complexes by zero preserves short exact sequences. -/
theorem shortExact_map_extendFunctor {S : ShortComplex (HomologicalComplex C c)}
    (hS : S.ShortExact) : (S.map (e.extendFunctor C)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i' => ?_
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS i
    refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S.X₁.extendXIso e hi).symm
      (S.X₂.extendXIso e hi).symm (S.X₃.extendXIso e hi).symm ?_ ?_) h
    · change (S.X₁.extendXIso e hi).inv ≫ (HomologicalComplex.extendMap S.f e).f i' =
        S.f.f i ≫ (S.X₂.extendXIso e hi).inv
      rw [HomologicalComplex.extendMap_f S.f e hi, Iso.inv_hom_id_assoc]
    · change (S.X₂.extendXIso e hi).inv ≫ (HomologicalComplex.extendMap S.g e).f i' =
        S.g.f i ≫ (S.X₃.extendXIso e hi).inv
      rw [HomologicalComplex.extendMap_f S.g e hi, Iso.inv_hom_id_assoc]
  · have hz : ∀ M : HomologicalComplex C c, IsZero ((M.extend e).X i') := fun M =>
      M.isZero_extend_X e i' fun i hi => hi' ⟨i, hi⟩
    exact
      { exact := ShortComplex.exact_of_isZero_X₂ _ (hz S.X₂)
        mono_f := ⟨fun _ _ _ => (hz S.X₁).eq_of_tgt _ _⟩
        epi_g := ⟨fun _ _ _ => (hz S.X₃).eq_of_src _ _⟩ }

/-- Extending the degrees of complexes by zero is an exact functor. -/
theorem preservesFinite_extendFunctor :
    PreservesFiniteLimits (e.extendFunctor C) ∧ PreservesFiniteColimits (e.extendFunctor C) :=
  ((e.extendFunctor C).exact_tfae.out 0 3).1 fun _ hS => shortExact_map_extendFunctor e hS

/-- Extending the degrees of complexes by zero preserves finite limits. -/
instance preservesFiniteLimits_extendFunctor : PreservesFiniteLimits (e.extendFunctor C) :=
  (preservesFinite_extendFunctor e).1

/-- Extending the degrees of complexes by zero preserves finite colimits. -/
instance preservesFiniteColimits_extendFunctor : PreservesFiniteColimits (e.extendFunctor C) :=
  (preservesFinite_extendFunctor e).2

section Quotients

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]

/-- A morphism into a biproduct followed by a morphism out of it, in terms of components. -/
theorem comp_desc_eq {Z A B Q : 𝒜} (x : Z ⟶ A ⊞ B) (c : A ⟶ Q) (d : B ⟶ Q) :
    x ≫ biprod.desc c d = (x ≫ biprod.fst) ≫ c + (x ≫ biprod.snd) ≫ d := by
  rw [biprod.desc_eq, Preadditive.comp_add, Category.assoc, Category.assoc]

variable {P A B T : 𝒜} (k : P ⟶ T) (i : A ⟶ T) (j : B ⟶ T) [Mono i] [Mono j]

/-- **Quotients by two subobjects.** For subobjects `A`, `B` of `T` and a morphism `P → T` whose
image is the intersection `A ∩ B`, the sequence `0 → T/P → T/A ⊞ T/B → T/(A + B) → 0`, with the
diagonal map and the difference map, is short exact. -/
theorem shortExact_quotients
    (hP : ∀ {Z : 𝒜} (x : Z ⟶ A) (y : Z ⟶ B), x ≫ i = y ≫ j → ∃ z : Z ⟶ P, z ≫ k = x ≫ i)
    {a : cokernel k ⟶ cokernel i} (ha : cokernel.π k ≫ a = cokernel.π i)
    {b : cokernel k ⟶ cokernel j} (hb : cokernel.π k ≫ b = cokernel.π j)
    {c : cokernel i ⟶ cokernel (biprod.desc i j)}
    (hc : cokernel.π i ≫ c = cokernel.π (biprod.desc i j))
    {d : cokernel j ⟶ cokernel (biprod.desc i j)}
    (hd : cokernel.π j ≫ d = cokernel.π (biprod.desc i j))
    (w : biprod.lift a b ≫ biprod.desc c (-d) = 0) :
    (ShortComplex.mk (biprod.lift a b) (biprod.desc c (-d)) w).ShortExact := by
  have hmono : Mono (biprod.lift a b) := by
    refine Preadditive.mono_of_cancel_zero _ fun {Z} x hx => ?_
    have hxa : x ≫ a = 0 := by
      have := congrArg (· ≫ biprod.fst) hx
      simpa using this
    have hxb : x ≫ b = 0 := by
      have := congrArg (· ≫ biprod.snd) hx
      simpa using this
    obtain ⟨Z', π, _, u, hu⟩ := surjective_up_to_refinements_of_epi (cokernel.π k) x
    have hui : u ≫ cokernel.π i = 0 := by
      rw [← ha, ← Category.assoc, ← hu, Category.assoc, hxa, comp_zero]
    have huj : u ≫ cokernel.π j = 0 := by
      rw [← hb, ← Category.assoc, ← hu, Category.assoc, hxb, comp_zero]
    obtain ⟨z, hz⟩ := hP ((ShortComplex.exact_cokernel i).lift u hui)
      ((ShortComplex.exact_cokernel j).lift u huj)
      (((ShortComplex.exact_cokernel i).lift_f u hui).trans
        ((ShortComplex.exact_cokernel j).lift_f u huj).symm)
    have hzu : z ≫ k = u := hz.trans ((ShortComplex.exact_cokernel i).lift_f u hui)
    rw [← cancel_epi π, hu, ← hzu, Category.assoc, cokernel.condition, comp_zero, comp_zero]
  have hepi : Epi (biprod.desc c (-d)) := by
    have h1 : Epi c := by
      have : Epi (cokernel.π i ≫ c) := by rw [hc]; infer_instance
      exact epi_of_epi (cokernel.π i) c
    exact epi_of_epi_fac (biprod.inl_desc c (-d))
  refine ShortComplex.ShortExact.mk ?_
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro Z x hx
  obtain ⟨Z₁, π₁, _, u, hu⟩ :=
    surjective_up_to_refinements_of_epi (cokernel.π i) (x ≫ biprod.fst)
  obtain ⟨Z₂, π₂, _, v, hv⟩ :=
    surjective_up_to_refinements_of_epi (cokernel.π j) (π₁ ≫ x ≫ biprod.snd)
  have hcd : (x ≫ biprod.fst) ≫ c = (x ≫ biprod.snd) ≫ d := by
    have h := (comp_desc_eq x c (-d)).symm.trans hx
    rwa [Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero] at h
  have huv : (π₂ ≫ u - v) ≫ cokernel.π (biprod.desc i j) = 0 := by
    rw [Preadditive.sub_comp, sub_eq_zero]
    calc (π₂ ≫ u) ≫ cokernel.π (biprod.desc i j)
        = π₂ ≫ (u ≫ cokernel.π i) ≫ c := by rw [Category.assoc, Category.assoc, hc]
      _ = π₂ ≫ π₁ ≫ (x ≫ biprod.fst) ≫ c := by rw [← hu, Category.assoc]
      _ = (π₂ ≫ π₁ ≫ x ≫ biprod.snd) ≫ d := by rw [hcd]; simp only [Category.assoc]
      _ = v ≫ cokernel.π (biprod.desc i j) := by rw [hv, Category.assoc, hd]
  obtain ⟨Z₃, π₃, _, t, ht⟩ :=
    (ShortComplex.exact_cokernel (biprod.desc i j)).exact_up_to_refinements _ huv
  have ht' : π₃ ≫ π₂ ≫ u - (t ≫ biprod.fst) ≫ i = π₃ ≫ v + (t ≫ biprod.snd) ≫ j := by
    have h := (Preadditive.comp_sub _ _ _).symm.trans (ht.trans (comp_desc_eq t i j))
    rw [sub_eq_iff_eq_add] at h ⊢
    rw [h]
    abel
  have hfst {W : 𝒜} (s : W ⟶ T) :
      ((s ≫ cokernel.π k) ≫ biprod.lift a b) ≫ biprod.fst = s ≫ cokernel.π i := by
    rw [Category.assoc, Category.assoc, biprod.lift_fst, ha]
  have hsnd {W : 𝒜} (s : W ⟶ T) :
      ((s ≫ cokernel.π k) ≫ biprod.lift a b) ≫ biprod.snd = s ≫ cokernel.π j := by
    rw [Category.assoc, Category.assoc, biprod.lift_snd, hb]
  refine ⟨Z₃, π₃ ≫ π₂ ≫ π₁, inferInstance,
    (π₃ ≫ π₂ ≫ u - (t ≫ biprod.fst) ≫ i) ≫ cokernel.π k, ?_⟩
  refine biprod.hom_ext _ _ ?_ ?_
  · calc ((π₃ ≫ π₂ ≫ π₁) ≫ x) ≫ biprod.fst
        = π₃ ≫ π₂ ≫ u ≫ cokernel.π i := by rw [← hu]; simp only [Category.assoc]
      _ = (π₃ ≫ π₂ ≫ u - (t ≫ biprod.fst) ≫ i) ≫ cokernel.π i := by
        rw [Preadditive.sub_comp, Category.assoc _ i, cokernel.condition, comp_zero, sub_zero]
        simp only [Category.assoc]
      _ = (((π₃ ≫ π₂ ≫ u - (t ≫ biprod.fst) ≫ i) ≫ cokernel.π k) ≫ biprod.lift a b) ≫
            biprod.fst := (hfst _).symm
  · calc ((π₃ ≫ π₂ ≫ π₁) ≫ x) ≫ biprod.snd
        = π₃ ≫ v ≫ cokernel.π j := by rw [← hv]; simp only [Category.assoc]
      _ = (π₃ ≫ v + (t ≫ biprod.snd) ≫ j) ≫ cokernel.π j := by
        rw [Preadditive.add_comp, Category.assoc _ j, cokernel.condition, comp_zero, add_zero,
          Category.assoc]
      _ = (((π₃ ≫ π₂ ≫ u - (t ≫ biprod.fst) ≫ i) ≫ cokernel.π k) ≫ biprod.lift a b) ≫
            biprod.snd := by rw [← ht']; exact (hsnd _).symm

end Quotients

section Retract

variable {𝒮 𝒜 : Type*} [Category 𝒮] [Category 𝒜] {F G : 𝒮 ⥤ 𝒜} (s : F ⟶ G) (r : G ⟶ F)
  {P A B T : 𝒮} {iA : P ⟶ A} {iB : P ⟶ B} {jA : A ⟶ T} {jB : B ⟶ T}

/-- A natural retract of a functor which sends a commutative square to a pushout square sends it
to a pushout square. -/
theorem isPushout_of_retract (hsr : ∀ X, s.app X ≫ r.app X = 𝟙 (F.obj X))
    (w : iA ≫ jA = iB ≫ jB) (h : IsPushout (G.map iA) (G.map iB) (G.map jA) (G.map jB)) :
    IsPushout (F.map iA) (F.map iB) (F.map jA) (F.map jB) := by
  have hc (S : PushoutCocone (F.map iA) (F.map iB)) :
      G.map iA ≫ r.app A ≫ S.inl = G.map iB ≫ r.app B ≫ S.inr := by
    rw [r.naturality_assoc, r.naturality_assoc, S.condition]
  refine ⟨⟨by rw [← F.map_comp, ← F.map_comp, w]⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun S => s.app T ≫ h.desc (r.app A ≫ S.inl) (r.app B ≫ S.inr) (hc S)) ?_ ?_ ?_⟩⟩
  · intro S
    rw [s.naturality_assoc, h.inl_desc, ← Category.assoc, hsr, Category.id_comp]
  · intro S
    rw [s.naturality_assoc, h.inr_desc, ← Category.assoc, hsr, Category.id_comp]
  · intro S m h₁ h₂
    have hm : r.app T ≫ m = h.desc (r.app A ≫ S.inl) (r.app B ≫ S.inr) (hc S) := by
      refine h.hom_ext ?_ ?_
      · rw [r.naturality_assoc, h₁, h.inl_desc]
      · rw [r.naturality_assoc, h₂, h.inr_desc]
    rw [← hm, ← Category.assoc, hsr, Category.id_comp]

/-- A natural retract of a functor which sends a commutative square to a pullback square sends it
to a pullback square. -/
theorem isPullback_of_retract (hsr : ∀ X, s.app X ≫ r.app X = 𝟙 (F.obj X))
    (w : iA ≫ jA = iB ≫ jB) (h : IsPullback (G.map iA) (G.map iB) (G.map jA) (G.map jB)) :
    IsPullback (F.map iA) (F.map iB) (F.map jA) (F.map jB) := by
  have hc (S : PullbackCone (F.map jA) (F.map jB)) :
      (S.fst ≫ s.app A) ≫ G.map jA = (S.snd ≫ s.app B) ≫ G.map jB := by
    rw [Category.assoc, Category.assoc, ← s.naturality, ← s.naturality, S.condition_assoc]
  refine ⟨⟨by rw [← F.map_comp, ← F.map_comp, w]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun S => h.lift (S.fst ≫ s.app A) (S.snd ≫ s.app B) (hc S) ≫ r.app P) ?_ ?_ ?_⟩⟩
  · intro S
    rw [Category.assoc, ← r.naturality, h.lift_fst_assoc, Category.assoc, hsr, Category.comp_id]
  · intro S
    rw [Category.assoc, ← r.naturality, h.lift_snd_assoc, Category.assoc, hsr, Category.comp_id]
  · intro S m h₁ h₂
    have hm : m ≫ s.app P = h.lift (S.fst ≫ s.app A) (S.snd ≫ s.app B) (hc S) := by
      refine h.hom_ext ?_ ?_
      · rw [Category.assoc, ← s.naturality, ← Category.assoc, h₁, h.lift_fst]
      · rw [Category.assoc, ← s.naturality, ← Category.assoc, h₂, h.lift_snd]
    rw [← hm, Category.assoc, hsr, Category.comp_id]

end Retract

section FiveLemma

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] {ι : Type*} {c : ComplexShape ι}

/-- Let `S → T` be a map of complexes with image `I`, and let `I → W → T` be monomorphisms, the
first a quasi-isomorphism. Then `T/S → T/W` is a quasi-isomorphism. -/
theorem quasiIso_cokernel_desc {S I W T : HomologicalComplex 𝒜 c} (e : S ⟶ I) [Epi e] (q : I ⟶ W)
    [Mono q] (hq : QuasiIso q) (m : W ⟶ T) [Mono m] (s : S ⟶ T) (hs : e ≫ q ≫ m = s)
    (w : s ≫ cokernel.π m = 0) : QuasiIso (cokernel.desc s (cokernel.π m) w) := by
  subst hs
  have h1 := SingularHomology.quasiIso_cokernel_map (q ≫ m) m q (𝟙 T) (Category.comp_id _) hq
    inferInstance
  have h2 : cokernel.desc (e ≫ q ≫ m) (cokernel.π m) w = (cokernelEpiComp e (q ≫ m)).hom ≫
      cokernel.map (q ≫ m) m q (𝟙 T) (Category.comp_id _) := by
    refine coequalizer.hom_ext ?_
    rw [cokernel.π_desc]
    refine Eq.trans ?_ (cokernel.π_desc_assoc _ _ _ _).symm
    exact ((cokernel.π_desc _ _ _).trans (Category.id_comp _)).symm
  rw [h2]
  infer_instance

end FiveLemma

section UnionSquare

open SingularHomology

variable {P A B T : SSet.{w}} {iA : P ⟶ A} {iB : P ⟶ B} {jA : A ⟶ T} {jB : B ⟶ T}
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

/-- The chain complexes of a union square of simplicial sets form a pullback square. -/
theorem isPullback_chainComplexMap (h : IsUnionSquare iA iB jA jB) :
    IsPullback (SSet.chainComplexMap iA R) (SSet.chainComplexMap iB R)
      (SSet.chainComplexMap jA R) (SSet.chainComplexMap jB R) :=
  have sq : CommSq (SSet.chainComplexMap iA R) (SSet.chainComplexMap iB R)
      (SSet.chainComplexMap jA R) (SSet.chainComplexMap jB R) :=
    ⟨(h.isPushout_chainComplexMap R).w⟩
  have := (h.shortComplex_shortExact R).mono_f
  ⟨sq, ⟨sq.isLimitEquivIsLimitKernelFork.symm (h.shortComplex_shortExact R).exact.fIsKernel⟩⟩

/-- The inclusion of the normalized chains into all chains, a natural transformation. -/
noncomputable def fromNormalized :
    SSet.normalizedChainComplexFunctorObj R ⟶ (SSet.chainComplexFunctor C).obj R where
  app X := X.fromNormalizedChainComplex R
  naturality _ _ f := SSet.normalizedChainComplexMap_comp_fromNormalizedChainComplex f R

/-- The normalized chain complexes of simplicial sets, with degrees in `ℤ`. -/
noncomputable abbrev normalizedChains : SSet.{w} ⥤ ChainComplex C ℤ :=
  SSet.normalizedChainComplexFunctorObj R ⋙ ComplexShape.embeddingDownNatToInt.extendFunctor C

/-- The normalized chain complexes of a union square of simplicial sets form a pushout square. -/
theorem isPushout_normalizedChains_map (h : IsUnionSquare iA iB jA jB) :
    IsPushout ((normalizedChains R).map iA) ((normalizedChains R).map iB)
      ((normalizedChains R).map jA) ((normalizedChains R).map jB) :=
  (isPushout_of_retract (fromNormalized R) (SSet.toNormalizedChainComplexNatTrans R)
    (fun X => X.fromNormalizedChainComplex_toNormalizedChainComplex R) h.comm
    (h.isPushout_chainComplexMap R)).map (ComplexShape.embeddingDownNatToInt.extendFunctor C)

/-- The normalized chain complexes of a union square of simplicial sets form a pullback
square. -/
theorem isPullback_normalizedChains_map (h : IsUnionSquare iA iB jA jB) :
    IsPullback ((normalizedChains R).map iA) ((normalizedChains R).map iB)
      ((normalizedChains R).map jA) ((normalizedChains R).map jB) :=
  (isPullback_of_retract (fromNormalized R) (SSet.toNormalizedChainComplexNatTrans R)
    (fun X => X.fromNormalizedChainComplex_toNormalizedChainComplex R) h.comm
    (isPullback_chainComplexMap R h)).map (ComplexShape.embeddingDownNatToInt.extendFunctor C)

/-- A map of simplicial sets which is injective on simplices induces a monomorphism of normalized
chain complexes. -/
theorem mono_normalizedChains_map {S T : SSet.{w}} (f : S ⟶ T)
    (hf : ∀ n : ℕ, Function.Injective (f.app (Opposite.op (SimplexCategory.mk n)))) :
    Mono ((normalizedChains R).map f) := by
  have h1 : Mono (SSet.chainComplexMap f R) := mono_chainComplexMap R f hf
  have h2 : Mono (S.fromNormalizedChainComplex R) := IsSplitMono.mono _
  have h3 : Mono (SSet.normalizedChainComplexMap f R ≫ T.fromNormalizedChainComplex R) := by
    rw [SSet.normalizedChainComplexMap_comp_fromNormalizedChainComplex]
    exact mono_comp _ _
  have h4 : Mono ((SSet.normalizedChainComplexFunctorObj R).map f) :=
    mono_of_mono (SSet.normalizedChainComplexMap f R) (T.fromNormalizedChainComplex R)
  exact (ComplexShape.embeddingDownNatToInt.extendFunctor C).map_mono _

/-- A map of simplicial sets which induces a quasi-isomorphism of chain complexes induces a
quasi-isomorphism of normalized chain complexes. -/
theorem quasiIso_normalizedChains_map {S T : SSet.{w}} (f : S ⟶ T)
    (hf : QuasiIso (SSet.chainComplexMap f R)) : QuasiIso ((normalizedChains R).map f) := by
  have h1 : QuasiIso (S.toNormalizedChainComplex R ≫ SSet.normalizedChainComplexMap f R) := by
    rw [SSet.toNormalizedChainComplex_normalizedChainComplexMap]
    infer_instance
  have h2 : QuasiIso (SSet.normalizedChainComplexMap f R) :=
    (quasiIso_iff_comp_left (S.toNormalizedChainComplex R) _).1 h1
  exact (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingDownNatToInt).2 h2

/-- In a simplicial set `Y` containing a union square, a normalized chain which comes from both
pieces comes from their intersection. -/
theorem exists_comp_normalizedChains_map_eq (h : IsUnionSquare iA iB jA jB) {Y : SSet.{w}}
    (t : T ⟶ Y) (ht : ∀ n : ℕ, Function.Injective (t.app (Opposite.op (SimplexCategory.mk n))))
    {k : P ⟶ Y} {i : A ⟶ Y} {j : B ⟶ Y} (hk : iA ≫ i = k) (hi : jA ≫ t = i) (hj : jB ≫ t = j)
    {Z : ChainComplex C ℤ} (x : Z ⟶ (normalizedChains R).obj A)
    (y : Z ⟶ (normalizedChains R).obj B)
    (hxy : x ≫ (normalizedChains R).map i = y ≫ (normalizedChains R).map j) :
    ∃ z : Z ⟶ (normalizedChains R).obj P,
      z ≫ (normalizedChains R).map k = x ≫ (normalizedChains R).map i := by
  subst hk hi hj
  have hm := mono_normalizedChains_map R t ht
  have hxy' : x ≫ (normalizedChains R).map jA = y ≫ (normalizedChains R).map jB := by
    rw [← cancel_mono ((normalizedChains R).map t), Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, hxy]
  refine ⟨(isPullback_normalizedChains_map R h).lift x y hxy', ?_⟩
  rw [Functor.map_comp, ← Category.assoc, IsPullback.lift_fst]

end UnionSquare

section Subspaces

open SingularHomology TopCat

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-- A chain of `X` which comes from `U` and from `V` comes from `U ∩ V`, for normalized chains. -/
theorem exists_comp_inclusionChains_eq {U V S : Set X} (hS : S = U ∩ V)
    {Z : ChainComplex (ModuleCat.{u} R) ℤ}
    (x : Z ⟶ (normalizedSingularChainFunctor R).obj (of U))
    (y : Z ⟶ (normalizedSingularChainFunctor R).obj (of V))
    (h : x ≫ inclusionChains R X U = y ≫ inclusionChains R X V) :
    ∃ z : Z ⟶ (normalizedSingularChainFunctor R).obj (of S),
      z ≫ inclusionChains R X S = x ≫ inclusionChains R X U := by
  subst hS
  exact exists_comp_normalizedChains_map_eq (ModuleCat.of R R) (isUnionSquare_cover U V)
    (smallSubcomplex (TopCat.of X) {U, V}).ι (fun _ => Subtype.val_injective) rfl
    (coverMapLeft_ι U V) (coverMapRight_ι U V) x y h

/-- The chain map of the inclusion of a subspace is a monomorphism. -/
instance mono_inclusionChains (U : Set X) : Mono (inclusionChains R X U) :=
  mono_normalizedChains_map (ModuleCat.of R R) (TopCat.toSSet.map (pair X U).hom)
    fun _ => injective_toSSet_map_app (pair X U).hom Subtype.val_injective _

/-- **The short exact sequence of the relative Mayer–Vietoris sequence.** For any two subsets
`K₁`, `K₂` of a space `X` the sequence
`0 → C(X)/C(X − K₁ ∪ K₂) → C(X)/C(X − K₁) ⊞ C(X)/C(X − K₂) → C(X)/(C(X − K₁) + C(X − K₂)) → 0`
of complexes of normalized chains is short exact. -/
theorem mayerVietorisShortComplex_shortExact (K₁ K₂ : Set X) :
    (mayerVietorisShortComplex R X K₁ K₂).ShortExact :=
  shortExact_quotients (inclusionChains R X (K₁ ∪ K₂)ᶜ) (inclusionChains R X K₁ᶜ)
    (inclusionChains R X K₂ᶜ)
    (fun x y h => exists_comp_inclusionChains_eq R X (Set.compl_union K₁ K₂) x y h)
    ((cokernel.π_desc _ _ _).trans (Category.id_comp _))
    ((cokernel.π_desc _ _ _).trans (Category.id_comp _))
    ((cokernel.π_desc _ _ _).trans (Category.id_comp _))
    ((cokernel.π_desc _ _ _).trans (Category.id_comp _)) _

/-- For closed subsets `K₁`, `K₂` the quotient `C(X)/(C(X − K₁) + C(X − K₂))` computes the homology
of the pair `(X, X − K₁ ∩ K₂)`. -/
theorem quasiIso_mayerVietorisComparison {K₁ K₂ : Set X} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂) :
    QuasiIso (mayerVietorisComparison R X K₁ K₂) := by
  have i₁ : K₁ᶜ ⊆ (K₁ ∩ K₂)ᶜ := Set.compl_subset_compl.2 Set.inter_subset_left
  have i₂ : K₂ᶜ ⊆ (K₁ ∩ K₂)ᶜ := Set.compl_subset_compl.2 Set.inter_subset_right
  have hsq := isUnionSquare_of_isEmbedding
    (subspaceInclusion (Set.inter_subset_left : K₁ᶜ ∩ K₂ᶜ ⊆ K₁ᶜ))
    (subspaceInclusion (Set.inter_subset_right : K₁ᶜ ∩ K₂ᶜ ⊆ K₂ᶜ))
    (subspaceInclusion i₁) (subspaceInclusion i₂) rfl
    (Topology.IsEmbedding.inclusion Set.inter_subset_left) (Topology.IsEmbedding.inclusion i₁)
    (Topology.IsEmbedding.inclusion i₂)
    (fun x y h =>
      have hxy : (x : X) = y := congrArg (fun z : ↥(K₁ ∩ K₂)ᶜ => (z : X)) h
      ⟨⟨x, x.2, hxy ▸ y.2⟩, rfl, Subtype.ext hxy⟩)
  have hcov : interior (Set.range (subspaceInclusion i₁).hom) ∪
      interior (Set.range (subspaceInclusion i₂).hom) = Set.univ := by
    have hr {K : Set X} (hK : IsClosed K) (i : Kᶜ ⊆ (K₁ ∩ K₂)ᶜ) :
        interior (Set.range (subspaceInclusion i).hom) = Subtype.val ⁻¹' Kᶜ := by
      have h : Set.range (subspaceInclusion i).hom = Subtype.val ⁻¹' Kᶜ := Set.range_inclusion i
      rw [h]
      exact (hK.isOpen_compl.preimage continuous_subtype_val).interior_eq
    rw [hr h₁ i₁, hr h₂ i₂, ← Set.preimage_union, ← Set.compl_inter]
    exact Set.eq_univ_of_forall fun x => x.2
  have hι : QuasiIso ((normalizedChains (ModuleCat.of R R)).map (smallSubcomplex _
      {Set.range (subspaceInclusion i₁).hom, Set.range (subspaceInclusion i₂).hom}).ι) :=
    quasiIso_normalizedChains_map _ _ (smallSimplicesHomotopyEquiv _ _
      (iUnion_interior_pair_eq_univ _ _ hcov) _).quasiIso_hom
  have hmono := mono_normalizedChains_map (ModuleCat.of R R) (smallSubcomplex _
      {Set.range (subspaceInclusion i₁).hom, Set.range (subspaceInclusion i₂).hom}).ι
    fun _ => Subtype.val_injective
  have hp := isPushout_normalizedChains_map (ModuleCat.of R R) hsq
  have hepi : Epi (biprod.desc ((normalizedChains (ModuleCat.of R R)).map
      (rangeMapLeft (subspaceInclusion i₁) (subspaceInclusion i₂)))
      ((normalizedChains (ModuleCat.of R R)).map
        (rangeMapRight (subspaceInclusion i₁) (subspaceInclusion i₂)))) := hp.epi_shortComplex_g
  have hm : Mono (inclusionChains R X (K₁ ∩ K₂)ᶜ) := mono_inclusionChains R X _
  refine @quasiIso_cokernel_desc _ _ _ _ _ _ _ _ _ _ hepi _ hmono hι
    (inclusionChains R X (K₁ ∩ K₂)ᶜ) hm (sumChainsMap R X K₁ᶜ K₂ᶜ) ?_ _
  have hc {K : Set X} (i : Kᶜ ⊆ (K₁ ∩ K₂)ᶜ) {S : SSet.{u}} (f : TopCat.toSSet.obj (of ↥Kᶜ) ⟶ S)
      (g : S ⟶ TopCat.toSSet.obj (of ↥(K₁ ∩ K₂)ᶜ)) (h : f ≫ g = TopCat.toSSet.map
        (subspaceInclusion i)) : (normalizedChains (ModuleCat.of R R)).map f ≫
      (normalizedChains (ModuleCat.of R R)).map g ≫ inclusionChains R X (K₁ ∩ K₂)ᶜ =
        inclusionChains R X Kᶜ := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ inclusionChains R X (K₁ ∩ K₂)ᶜ) ((Functor.map_comp _ f g).symm.trans
      (congrArg (normalizedChains (ModuleCat.of R R)).map h))).trans ?_
    exact ((normalizedSingularChainFunctor R).map_comp (subspaceInclusion i)
      (pair X (K₁ ∩ K₂)ᶜ).hom).symm
  refine biprod.hom_ext' _ _ ?_ ?_
  · exact ((biprod.inl_desc_assoc _ _ _).trans (hc i₁ _ _ (rangeMapLeft_ι _ _))).trans
      (biprod.inl_desc _ _).symm
  · exact ((biprod.inr_desc_assoc _ _ _).trans (hc i₂ _ _ (rangeMapRight_ι _ _))).trans
      (biprod.inr_desc _ _).symm

end Subspaces

end Extend

end Published2.RelativeMayerVietoris
