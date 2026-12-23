import Canon.Lemmas.GeometricCanonicalBasis.Lisse
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.CategoryTheory.ObjectProperty.Kernels

/-!
# Morphisms of lisse sheaves

On an irreducible scheme the rank of a morphism of lisse sheaves is constant. Hence its kernel,
image and cokernel are lisse.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {F G : AdicSheaf ℓ X} (φ : F ⟶ G)
  {V V' : X.ProEt} {I J I' J' : Type*} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  {e : I → F.val.obj (op V)} {t : J → G.val.obj (op V)} {e' : I' → F.val.obj (op V')}
  {t' : J' → G.val.obj (op V')}

omit [Fintype I] in
/-- The matrix of a morphism with respect to the restrictions of two families of sections is the
restriction of the matrix. -/
theorem app_restrict_eq_linearCombination {M : Matrix I J ((coefficientSheaf ℓ X).obj.obj (op V))}
    (hM : ∀ i, φ.val.app (op V) (e i) = Fintype.linearCombination _ t (M i)) (g : V' ⟶ V) (i : I) :
    φ.val.app (op V') (F.val.restrictₛₗ g.op (e i)) = Fintype.linearCombination _
      (fun j ↦ G.val.restrictₛₗ g.op (t j)) (M.map ((coefficientSheaf ℓ X).obj.map g.op) i) := by
  rw [app_restrict, hM, restrict_linearCombination]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Points of two objects of the pro-étale site with the same image in the scheme come from a common
object. -/
theorem exists_hom_of_hom_eq {v : V.left} {v' : V'.left} (h : V.hom v = V'.hom v') :
    ∃ (W : X.ProEt) (g : W ⟶ V) (g' : W ⟶ V') (w : W.left), g.left w = v ∧ g'.left w = v' := by
  obtain ⟨w, h₁, h₂⟩ := Scheme.Pullback.exists_preimage_pullback v v' h
  exact ⟨Scheme.ProEt.mk (pullback.fst V.hom V'.hom ≫ V.hom),
    MorphismProperty.Over.homMk (pullback.fst V.hom V'.hom) rfl trivial,
    MorphismProperty.Over.homMk (pullback.snd V.hom V'.hom) pullback.condition.symm trivial, w,
    h₁, h₂⟩

omit [Fintype I] [Fintype J] in
/-- The value of the restriction of a matrix at a point is the value of the matrix at its image. -/
theorem map_coefficientEval (g : V' ⟶ V) (v : V'.left)
    (M : Matrix I J ((coefficientSheaf ℓ X).obj.obj (op V))) :
    (M.map ((coefficientSheaf ℓ X).obj.map g.op)).map (coefficientEval V' v) =
      M.map (coefficientEval V (g.left v)) :=
  rfl

omit [Fintype I'] in
/-- The rank of a morphism at a point depends only on the image of the point in the scheme. -/
theorem rank_le_of_hom_eq {M : Matrix I J ((coefficientSheaf ℓ X).obj.obj (op V))}
    {M' : Matrix I' J' ((coefficientSheaf ℓ X).obj.obj (op V'))} (he : IsLocalBasis e)
    (ht' : IsLocalBasis t')
    (hM : ∀ i, φ.val.app (op V) (e i) = Fintype.linearCombination _ t (M i))
    (hM' : ∀ i, φ.val.app (op V') (e' i) = Fintype.linearCombination _ t' (M' i))
    {v : V.left} {v' : V'.left} (h : V.hom v = V'.hom v') :
    (M'.map (coefficientEval V' v')).rank ≤ (M.map (coefficientEval V v)).rank := by
  obtain ⟨W, g, g', w, rfl, rfl⟩ := exists_hom_of_hom_eq h
  rw [← map_coefficientEval, ← map_coefficientEval]
  exact rank_map_matrix_le (coefficientEval W w) (φ.val.app (op W)).hom (he.restrict g).bijective.2
    (ht'.restrict g').bijective (app_restrict_eq_linearCombination φ hM g)
    (app_restrict_eq_linearCombination φ hM' g')

/-- The coefficients have the same value at a point and at its specialisations. -/
theorem coefficientEval_eq_of_specializes {v v' : V.left} (h : v' ⤳ v) :
    coefficientEval (ℓ := ℓ) V v' = coefficientEval V v :=
  RingHom.ext fun (s : ULift.{u + 1} (adicFunctions ℓ V.left)) ↦ (h.map s.down.1.continuous).eq

omit [Fintype I'] in
/-- On an irreducible scheme the rank of a morphism of lisse sheaves is constant. -/
theorem rank_le [IrreducibleSpace X] {M : Matrix I J ((coefficientSheaf ℓ X).obj.obj (op V))}
    {M' : Matrix I' J' ((coefficientSheaf ℓ X).obj.obj (op V'))} (he : IsLocalBasis e)
    (ht' : IsLocalBasis t')
    (hM : ∀ i, φ.val.app (op V) (e i) = Fintype.linearCombination _ t (M i))
    (hM' : ∀ i, φ.val.app (op V') (e' i) = Fintype.linearCombination _ t' (M' i))
    (v : V.left) (v' : V'.left) :
    (M'.map (coefficientEval V' v')).rank ≤ (M.map (coefficientEval V v)).rank := by
  have key {V : X.ProEt} (v : V.left) : ∃ v' : V.left, v' ⤳ v ∧ V.hom v' = genericPoint X :=
    Flat.generalizingMap V.hom (genericPoint_specializes (α := X) _)
  obtain ⟨w, h, hw⟩ := key v
  obtain ⟨w', h', hw'⟩ := key v'
  rw [← coefficientEval_eq_of_specializes h, ← coefficientEval_eq_of_specializes h']
  exact rank_le_of_hom_eq φ he ht' hM hM' (hw.trans hw'.symm)

/-- On an irreducible scheme, a morphism of lisse sheaves has locally the form of a projection onto
a part of a basis. -/
theorem exists_isLocalBasis_app [IrreducibleSpace X] (he : IsLocalBasis e) (ht : IsLocalBasis t)
    (v : V.left) : ∃ (W : V.left.Opens) (m q : ℕ) (a : Fin m → I) (c : Fin q → J)
      (B : Matrix I (Fin m) ((coefficientSheaf ℓ X).obj.obj (op (proEtOpen V W)))), v ∈ W ∧
      IsLocalBasis (Sum.elim
        (fun k ↦ φ.val.app (op (proEtOpen V W)) (F.val.restrictₛₗ (proEtOpenι V W).op (e (a k))))
        fun k ↦ G.val.restrictₛₗ (proEtOpenι V W).op (t (c k))) ∧
      ∀ i, φ.val.app (op (proEtOpen V W)) (F.val.restrictₛₗ (proEtOpenι V W).op (e i)) =
        Fintype.linearCombination _ (fun k ↦ φ.val.app (op (proEtOpen V W))
          (F.val.restrictₛₗ (proEtOpenι V W).op (e (a k)))) (B i) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Matrix I J _, ∀ i, Fintype.linearCombination _ t (M i) =
      φ.val.app (op V) (e i) := Classical.skolem.1 fun i ↦ ht.bijective.2 _
  obtain ⟨Q, a, -, ha, ha'⟩ :=
    exists_linearIndependent' (PadicAlgCl ℓ) (M.map (coefficientEval V v))
  have : Finite Q := ha'.finite
  let a' : Fin (Nat.card Q) → I := fun k ↦ a ((Finite.equivFin Q).symm k)
  have hr : (M.map (coefficientEval V v)).rank = Nat.card Q := by
    have := Fintype.ofFinite Q
    rw [Matrix.rank_eq_finrank_span_row, Nat.card_eq_fintype_card, ← finrank_span_eq_card ha', ha]
    rfl
  obtain ⟨W, q, c, hv, hb⟩ := ht.exists_extend (M.submatrix a' id) v
    (ha'.comp _ (Finite.equivFin Q).symm.injective)
  let b : Fin (Nat.card Q) ⊕ Fin q → G.val.obj (op (proEtOpen V W)) := Sum.elim
    (fun k ↦ φ.val.app (op (proEtOpen V W)) (F.val.restrictₛₗ (proEtOpenι V W).op (e (a' k))))
    fun k ↦ G.val.restrictₛₗ (proEtOpenι V W).op (t (c k))
  have hb : IsLocalBasis b := by
    convert hb using 1
    exact funext (Sum.rec (fun k ↦ (app_restrict φ _ _).trans (congrArg _ (hM _).symm)) fun _ ↦ rfl)
  obtain ⟨N, hN⟩ : ∃ N : Matrix I (Fin (Nat.card Q) ⊕ Fin q) _, ∀ i,
      Fintype.linearCombination _ b (N i) =
        φ.val.app (op (proEtOpen V W)) (F.val.restrictₛₗ (proEtOpenι V W).op (e i)) :=
    Classical.skolem.1 fun i ↦ hb.bijective.2 _
  have hN' (k : Fin (Nat.card Q)) : N (a' k) = Pi.single (.inl k) 1 := hb.bijective.1 <| by
    rw [hN, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have hz (i : I) (p : Fin q) : N i (.inr p) = 0 := by
    refine ULift.down_injective (Subtype.ext (ContinuousMap.ext fun w ↦ ?_))
    let ev := coefficientEval (ℓ := ℓ) (proEtOpen V W) w
    exact apply_inr_eq_zero_of_rank_le (N := N.map ev) a'
      (fun k ↦ funext fun j ↦ (congrArg ev (congrFun (hN' k) j)).trans (map_single_one ev _ _))
      ((rank_le φ he hb (fun i ↦ (hM i).symm) (fun i ↦ (hN i).symm) v w).trans
        (hr.le.trans_eq (Fintype.card_fin _).symm)) i p
  refine ⟨W, _, q, a', c, fun i k ↦ N i (.inl k), hv, hb, fun i ↦ (hN i).symm.trans ?_⟩
  have h : N i = Sum.elim (fun k ↦ N i (.inl k)) 0 := funext (Sum.rec (fun _ ↦ rfl) (hz i))
  rw [h]
  exact (linearCombination_sumElim _ _ _ _).trans (by rw [map_zero, add_zero])

/-- On an irreducible scheme, the image and the cokernel of a morphism of lisse sheaves are
lisse. -/
theorem isLisse_image_cokernel [IrreducibleSpace X] {S : ShortComplex (AdicSheaf ℓ X)}
    (hS : S.ShortExact) (p : F ⟶ S.X₁) [Epi p] (hF : F.IsLisse) (h₂ : S.X₂.IsLisse) :
    S.X₁.IsLisse ∧ S.X₃.IsLisse := by
  have := hS.mono_f
  have key (U : X.ProEt) : freeSieve S.X₁ U ⊓ freeSieve S.X₃ U ∈ Scheme.ProEt.topology X U := by
    rw [isLisse_iff_forall_mem] at hF h₂
    refine (Scheme.ProEt.topology X).transitive
      ((Scheme.ProEt.topology X).intersection_covering (hF U) (h₂ U)) _ ?_
    rintro V f ⟨⟨m, e, he⟩, n, t, ht⟩
    choose W k q a c B hv hb hB using exists_isLocalBasis_app (p ≫ S.f) he ht
    refine mem_topology_of_opens W (fun v ↦ ⟨v, hv v⟩) _ fun v ↦ ?_
    have hs := isLocalBasis_of_epi p (he.restrict (proEtOpenι V (W v)))
      (fun _ ↦ injective_linearCombination_of_isLocalBasis S.f (hb v)) (B := B v) fun i ↦
        injective_app S.f _ ((hB v i).trans (map_linearCombination (S.f.val.app _).hom _ _).symm)
    exact ⟨⟨_, _, hs⟩, _, _, isLocalBasis_cokernel hS hs (hb v)⟩
  simp only [isLisse_iff_forall_mem]
  exact ⟨fun U ↦ GrothendieckTopology.superset_covering _ inf_le_left (key U),
    fun U ↦ GrothendieckTopology.superset_covering _ inf_le_right (key U)⟩

/-- On an irreducible scheme a lisse sheaf has constant rank. -/
theorem card_le_of_isLocalBasis [IrreducibleSpace X] {e' : I' → F.val.obj (op V')}
    (he : IsLocalBasis e) (he' : IsLocalBasis e') (v : V.left) (v' : V'.left) :
    Fintype.card I' ≤ Fintype.card I := by
  classical
  have h := rank_le (𝟙 F) he he' (M := 1) (M' := 1) (fun i ↦ (linearCombination_one e i).symm)
    (fun i ↦ (linearCombination_one e' i).symm) v v'
  simpa using h

/-- On an irreducible scheme, a lisse sheaf is zero if its inverse image on some nonempty scheme is
zero. -/
theorem AdicSheaf.IsLisse.isZero_of_isZero_pullback {Y : Scheme.{u}} [IrreducibleSpace X]
    [Nonempty Y] (hF : F.IsLisse) (f : Y ⟶ X) (h : IsZero ((AdicSheaf.pullback ℓ f).obj F)) :
    IsZero F := by
  obtain ⟨J, V, hV, h'⟩ := isLisse_iff_pullback.1 hF
  obtain ⟨j, hw⟩ := exists_nonempty_of_coversTop ℓ (coversTop_proEtBaseChange f hV)
  obtain ⟨I, hI, h'⟩ := h' j
  obtain ⟨e'⟩ := nonempty_pullback_iso_free f h'
  have hI' : IsEmpty I := by
    refine ⟨fun i ↦ not_isZero_unit (ℓ := ℓ) (X := ((proEtBaseChange f).obj (V j)).left) ?_⟩
    exact ((Functor.map_isZero _ h).of_iso e'.symm).of_mono (Sigma.ι (fun _ : I ↦ _) i)
  have := Fintype.ofFinite I
  obtain ⟨e, he⟩ := (nonempty_over_iso_free_iff (M := F)).1 ((nonempty_over_iff_pullback _ I).2 h')
  have v : (V j).left := proEtBaseChangeFst f (V j) (Classical.arbitrary _)
  have key (U : X.ProEt) : Subsingleton (F.val.obj (op U)) := by
    refine ⟨fun s t ↦ F.isSheaf.isSeparated U _ (isLisse_iff_forall_mem.1 hF U) s t
      fun W g ⟨n, a, ha⟩ ↦ ?_⟩
    have : Subsingleton (Fin n → (coefficientSheaf ℓ X).obj.obj (op W)) := by
      cases isEmpty_or_nonempty W.left with
      | inl _ => exact ⟨fun x y ↦ funext fun i ↦
          ULift.down_injective (Subtype.ext (ContinuousMap.ext fun w ↦ isEmptyElim w))⟩
      | inr _ =>
        have h := card_le_of_isLocalBasis he ha v (Classical.arbitrary _)
        rw [Fintype.card_fin, Fintype.card_eq_zero, Nat.le_zero] at h
        subst h
        infer_instance
    exact ha.bijective.2.subsingleton.elim _ _
  refine (IsZero.iff_id_eq_zero _).2 ?_
  ext ⟨U⟩ s
  exact (key U).elim _ _

section Abelian

variable [IrreducibleSpace X] (hF : F.IsLisse) (hG : G.IsLisse)
include hF hG

/-- On an irreducible scheme, the image of a morphism of lisse sheaves is lisse. -/
theorem AdicSheaf.IsLisse.image : AdicSheaf.IsLisse (Abelian.image φ) :=
  (isLisse_image_cokernel (S := .mk (kernel.ι (cokernel.π φ)) (cokernel.π φ) (kernel.condition _))
    { exact := ShortComplex.exact_kernel _ } (Abelian.factorThruImage φ) hF hG).1

/-- On an irreducible scheme, the cokernel of a morphism of lisse sheaves is lisse. -/
theorem AdicSheaf.IsLisse.cokernel : AdicSheaf.IsLisse (cokernel φ) :=
  (isLisse_image_cokernel (S := .mk (kernel.ι (cokernel.π φ)) (cokernel.π φ) (kernel.condition _))
    { exact := ShortComplex.exact_kernel _ } (Abelian.factorThruImage φ) hF hG).2

/-- On an irreducible scheme, the kernel of a morphism of lisse sheaves is lisse. -/
theorem AdicSheaf.IsLisse.kernel : AdicSheaf.IsLisse (kernel φ) := by
  have h : AdicSheaf.IsLisse (Limits.kernel (Abelian.factorThruImage φ)) :=
    .kernel_of_epi (S := .mk _ (Abelian.factorThruImage φ) (kernel.condition _))
      { exact := ShortComplex.exact_kernel _ } hF (hF.image φ hG)
  exact isLisse_of_iso ((kernelCompMono _ (Abelian.image.ι φ)).symm ≪≫
    kernelIsoOfEq (Abelian.image.fac φ)) h

end Abelian

instance : ObjectProperty.IsClosedUnderIsomorphisms (AdicSheaf.IsLisse (ℓ := ℓ) (X := X)) :=
  ⟨fun e h ↦ isLisse_of_iso e h⟩

instance : ObjectProperty.ContainsZero (AdicSheaf.IsLisse (ℓ := ℓ) (X := X)) :=
  ⟨_, isZero_free PEmpty, isLisse_free PEmpty⟩

instance : ObjectProperty.IsClosedUnderExtensions (AdicSheaf.IsLisse (ℓ := ℓ) (X := X)) :=
  ⟨fun hS h₁ h₃ ↦ .of_shortExact hS h₁ h₃⟩

instance [IrreducibleSpace X] :
    ObjectProperty.IsClosedUnderKernels (AdicSheaf.IsLisse (ℓ := ℓ) (X := X)) where
  kernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    exact isLisse_of_iso ((kernelIsKernel f).conePointUniqueUpToIso hk) (hf.1.kernel f hf.2)

instance [IrreducibleSpace X] :
    ObjectProperty.IsClosedUnderCokernels (AdicSheaf.IsLisse (ℓ := ℓ) (X := X)) where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    exact isLisse_of_iso ((cokernelIsCokernel f).coconePointUniqueUpToIso hk)
      (hf.1.cokernel f hf.2)

end ComparisonTheorems.GeometricCanonicalBasis
