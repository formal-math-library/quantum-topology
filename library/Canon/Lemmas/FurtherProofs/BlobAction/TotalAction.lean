/-
The total complex of a simplicial complex on which simplices act.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Total
import Canon.Lemmas.StatementNotions.ChainPairing.Shuffle

/-!
# The action of chains on a total complex

Let the simplices of a simplicial set `S` act on a simplicial complex of modules `M`, dimension by
dimension.  Then the chains of `S` act on the total complex of `M`, by shuffles.

## Main definitions

* `FurtherProofs.BlobAction.SimplexAction S M`: actions of simplices.
* `FurtherProofs.BlobAction.totalAction`: the action of chains on the total complex.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open ChainFactorization.EilenbergZilber FieldTheoryResults.BlobAction
open StatementNotions.ChainPairing

universe u

noncomputable section

namespace FurtherProofs.BlobAction

variable {R : Type u} [CommRing R] 

/-- An **action** of the simplices of `S` on a simplicial complex of modules. -/
structure SimplexAction (S : SSet.{u}) (M : SimplicialObject (ChainComplex (ModuleCat.{u} R) ℕ))
    where
  /-- The action of the simplices of one dimension. -/
  act : ∀ n : SimplexCategoryᵒᵖ, S.obj n → (M.obj n ⟶ M.obj n)
  /-- The action commutes with the simplicial operators. -/
  act_map : ∀ {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (σ : S.obj m),
    act m σ ≫ M.map θ = M.map θ ≫ act n (S.map θ σ)

variable (M : SimplicialObject (ChainComplex (ModuleCat.{u} R) ℕ))

/-- The simplicial set of the elements of one internal degree. -/
abbrev partSet (s : ℕ) : SSet.{u} :=
  ((SimplicialObject.whiskering _ _).obj
    (HomologicalComplex.eval _ _ s ⋙ forget (ModuleCat.{u} R))).obj M

/-- The chains on elements, evaluated. -/
def evalChain (s q : ℕ) :
    ((partSet M s).chainComplex (ModuleCat.of R R)).X q →ₗ[R] (M _⦋q⦌).X s :=
  chainLift R (K := partSet M s) fun y => y

variable {M}

theorem evalChain_simplexChain {s q : ℕ} (y : (partSet M s) _⦋q⦌) :
    evalChain M s q (simplexChain R y) = y :=
  chainLift_simplexChain R _ y

theorem evalChain_surjective (s q : ℕ) : Function.Surjective (evalChain M s q) :=
  fun y => ⟨simplexChain R (K := partSet M s) y, evalChain_simplexChain y⟩

variable {S : SSet.{u}} (α : SimplexAction S M)

/-- The action on elements of one internal degree. -/
def actSet (s n : ℕ) (σ : S _⦋n⦌) (y : (partSet M s) _⦋n⦌) : (partSet M s) _⦋n⦌ :=
  ((α.act _ σ).f s).hom y

theorem map_actSet (s : ℕ) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : S _⦋n⦌) (y : (partSet M s) _⦋n⦌) :
    (partSet M s).map θ.op (actSet α s n σ y) =
      actSet α s m (S.map θ.op σ) ((partSet M s).map θ.op y) :=
  congr((HomologicalComplex.Hom.f $(α.act_map θ.op σ) s).hom y)

/-- The action of one simplex on simplices of dimension `q`. -/
def simplexAct (s p q n : ℕ) (σ : S _⦋p⦌) : (M _⦋q⦌).X s →ₗ[R] (M _⦋n⦌).X s :=
  ∑ T ∈ (Finset.range n).powersetCard p, EZ.sgn p T •
    (((α.act _ (S.map (gop n p (EZ.lv T) (EZ.lv_mono T)).op σ)).f s).hom ∘ₗ
      ((M.map (gop n q (fun x => x - EZ.lv T x) (EZ.bmono T)).op).f s).hom)

theorem simplexAct_apply (s p q n : ℕ) (σ : S _⦋p⦌) (y : (M _⦋q⦌).X s) :
    simplexAct α s p q n σ y = ∑ T ∈ (Finset.range n).powersetCard p, EZ.sgn p T •
      ((α.act _ (S.map (gop n p (EZ.lv T) (EZ.lv_mono T)).op σ)).f s).hom
        (((M.map (gop n q (fun x => x - EZ.lv T x) (EZ.bmono T)).op).f s).hom y) := by
  simp only [simplexAct, LinearMap.sum_apply]
  rfl

/-- The action of chains on simplices of dimension `q`. -/
def chainAct (s p q n : ℕ) :
    (S.chainComplex (ModuleCat.of R R)).X p →ₗ[R] (M _⦋q⦌).X s →ₗ[R] (M _⦋n⦌).X s :=
  chainLift R (simplexAct α s p q n)

/-- The action of chains is the shuffle pairing, evaluated. -/
theorem evalChain_pairing (s : ℕ) {p q n : ℕ} (h : p + q = n)
    (a : (S.chainComplex (ModuleCat.of R R)).X p)
    (c : ((partSet M s).chainComplex (ModuleCat.of R R)).X q) :
    evalChain M s n (pairing (ezHom R (actSet α s) (map_actSet α s)) h a c) =
      chainAct α s p q n a (evalChain M s q c) := by
  suffices e : (pairing (ezHom R (actSet α s) (map_actSet α s)) h).compr₂ (evalChain M s n) =
      (chainAct α s p q n).compl₂ (evalChain M s q) from congr($e a c)
  refine chain_ext R fun σ => chain_ext R fun y => ?_
  simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, pairing_ezHom, map_sum, map_zsmul,
    chainAct, chainLift_simplexChain, shuffleTerm, evalChain_simplexChain]
  exact (simplexAct_apply α s p q n σ y).symm

theorem evalChain_d (s q : ℕ) (c : ((partSet M s).chainComplex (ModuleCat.of R R)).X q) :
    evalChain M s (q - 1)
        ((((partSet M s).chainComplex (ModuleCat.of R R)).d q (q - 1)).hom c) =
      faceSum M q s (evalChain M s q c) := by
  rcases q with _ | q
  · rw [((partSet M s).chainComplex (ModuleCat.of R R)).shape 0 (0 - 1) (by simp), faceSum,
      (faceBicomplex M).shape 0 (0 - 1) (by simp)]
    exact map_zero _
  · suffices e : evalChain M s q ∘ₗ
        (((partSet M s).chainComplex (ModuleCat.of R R)).d (q + 1) q).hom =
          faceSum M (q + 1) s ∘ₗ evalChain M s (q + 1) from congr($e c)
    refine chain_ext R fun y => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, d_simplexChain, map_sum,
      evalChain_simplexChain]
    simp only [map_zsmul, evalChain_simplexChain]
    exact (faceSum_succ q s y).symm

theorem d_chain_zero (a : (S.chainComplex (ModuleCat.of R R)).X 0) (i : ℕ) :
    ((S.chainComplex (ModuleCat.of R R)).d 0 i).hom a = 0 := by
  rw [(S.chainComplex (ModuleCat.of R R)).shape 0 i (by simp)]
  rfl

theorem faceSum_zero (s : ℕ) : faceSum M 0 s = 0 := by
  rw [faceSum, (faceBicomplex M).shape 0 (0 - 1) (by simp)]
  rfl

/-- The action of chains obeys the Leibniz rule for the alternating sums of the faces. -/
theorem faceSum_chainAct (s : ℕ) {p q m : ℕ} (h : p + q = m + 1)
    (a : (S.chainComplex (ModuleCat.of R R)).X p) (y : (M _⦋q⦌).X s) :
    faceSum M (m + 1) s (chainAct α s p q (m + 1) a y) =
      chainAct α s (p - 1) q m (((S.chainComplex (ModuleCat.of R R)).d p (p - 1)).hom a) y +
        (-1 : R) ^ p • chainAct α s p (q - 1) m a (faceSum M q s y) := by
  obtain ⟨c, rfl⟩ := evalChain_surjective s q y
  rw [← evalChain_pairing α s h]
  refine (evalChain_d s (m + 1) _).symm.trans ((congrArg (evalChain M s m) (pairing_leibniz
    (ezHom R (actSet α s) (map_actSet α s)) h rfl a c)).trans ?_)
  rw [map_add, map_smul]
  congr 1
  · split_ifs with hp
    · rw [evalChain_pairing]
    · obtain rfl : p = 0 := by omega
      rw [d_chain_zero, map_zero, map_zero, LinearMap.zero_apply]
  · congr 1
    split_ifs with hq
    · rw [evalChain_pairing, evalChain_d]
    · obtain rfl : q = 0 := by omega
      rw [faceSum_zero, LinearMap.zero_apply, map_zero, map_zero]

/-- The action of chains commutes with the internal differentials. -/
theorem d_chainAct (s p q n : ℕ) (a : (S.chainComplex (ModuleCat.of R R)).X p)
    (y : (M _⦋q⦌).X s) :
    ((M _⦋n⦌).d s (s - 1)).hom (chainAct α s p q n a y) =
      chainAct α (s - 1) p q n a (((M _⦋q⦌).d s (s - 1)).hom y) := by
  suffices e : (chainAct α s p q n).compr₂ ((M _⦋n⦌).d s (s - 1)).hom =
      (chainAct α (s - 1) p q n).compl₂ ((M _⦋q⦌).d s (s - 1)).hom from congr($e a y)
  refine chain_ext R fun σ => LinearMap.ext fun y => ?_
  simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, chainAct, chainLift_simplexChain,
    simplexAct_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun T _ => congrArg _ ?_
  exact congr(ModuleCat.Hom.hom $((M.map (gop n q (fun x => x - EZ.lv T x) (EZ.bmono T)).op ≫
    α.act _ (S.map (gop n p (EZ.lv T) (EZ.lv_mono T)).op σ)).comm s (s - 1)) y)

/-- The action of chains on the total complex, in one degree. -/
def degreeAct (k l n : ℕ) :
    (S.chainComplex (ModuleCat.of R R)).X k →ₗ[R] (total M).X l →ₗ[R] (total M).X n :=
  LinearMap.flip (totalLift fun q s =>
    LinearMap.flip ((chainAct α s k q (k + q)).compr₂ (incl M (k + q) s n)))

theorem degreeAct_incl {k l n q s r : ℕ} (h : k + l = n) (hr : k + q = r)
    (a : (S.chainComplex (ModuleCat.of R R)).X k) (y : (M _⦋q⦌).X s) :
    degreeAct α k l n a (incl M q s l y) = incl M r s n (chainAct α s k q r a y) := by
  subst hr
  by_cases hl : q + s = l
  · rw [degreeAct, LinearMap.flip_apply, totalLift_incl _ hl]
    rfl
  · rw [incl_eq_zero M hl, incl_eq_zero M (show k + q + s ≠ n by omega)]
    exact map_zero _

theorem d_incl_pred {q s l : ℕ} (h : q + s = l) (y : (M _⦋q⦌).X s) :
    ((total M).d l (l - 1)).hom (incl M q s l y) =
      incl M (q - 1) s (l - 1) (faceSum M q s y) +
        (-1 : R) ^ q • incl M q (s - 1) (l - 1) (((M _⦋q⦌).d s (s - 1)).hom y) := by
  rcases l with _ | l
  · obtain ⟨rfl, rfl⟩ : q = 0 ∧ s = 0 := by omega
    rw [(total M).shape 0 (0 - 1) (by simp), (M _⦋0⦌).shape 0 (0 - 1) (by simp), faceSum_zero]
    exact ((congrArg₂ (· + ·) (map_zero _) ((congrArg _ (map_zero _)).trans (smul_zero _))).trans
      (add_zero _)).symm
  · exact d_incl q s l y h

theorem incl_faceSum_chainAct {k l m q s : ℕ} (h : k + l = m + 1) (hl : q + s = l)
    (a : (S.chainComplex (ModuleCat.of R R)).X k) (y : (M _⦋q⦌).X s) :
    incl M (k + q - 1) s m (faceSum M (k + q) s (chainAct α s k q (k + q) a y)) =
      degreeAct α (k - 1) l m (((S.chainComplex (ModuleCat.of R R)).d k (k - 1)).hom a)
        (incl M q s l y) +
      (-1 : R) ^ k • degreeAct α k (l - 1) m a (incl M (q - 1) s (l - 1) (faceSum M q s y)) := by
  have h₁ : ∀ r, k + q = r + 1 → degreeAct α (k - 1) l m
      (((S.chainComplex (ModuleCat.of R R)).d k (k - 1)).hom a) (incl M q s l y) =
      incl M r s m (chainAct α s (k - 1) q r
        (((S.chainComplex (ModuleCat.of R R)).d k (k - 1)).hom a) y) := fun r hr => by
    rcases k with _ | k
    · rw [d_chain_zero, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · exact degreeAct_incl α (by omega) (by omega) _ _
  have h₂ : ∀ r, k + q = r + 1 → degreeAct α k (l - 1) m a
      (incl M (q - 1) s (l - 1) (faceSum M q s y)) =
      incl M r s m (chainAct α s k (q - 1) r a (faceSum M q s y)) := fun r hr => by
    rcases q with _ | q
    · rw [faceSum_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero, map_zero]
    · exact degreeAct_incl α (by omega) (by omega) _ _
  obtain hr | ⟨r, hr⟩ : k + q = 0 ∨ ∃ r, k + q = r + 1 := by
    rcases k + q with _ | r
    exacts [.inl rfl, .inr ⟨r, rfl⟩]
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ q = 0 := by omega
    rw [faceSum_zero, d_chain_zero]
    simp
  · rw [h₁ r hr, h₂ r hr, ← map_smul, ← map_add, ← faceSum_chainAct α s hr, hr]
    rfl

/-- The action of chains on the total complex obeys the Leibniz rule. -/
theorem d_degreeAct {k l m : ℕ} (h : k + l = m + 1)
    (a : (S.chainComplex (ModuleCat.of R R)).X k) (y : (total M).X l) :
    ((total M).d (m + 1) m).hom (degreeAct α k l (m + 1) a y) =
      degreeAct α (k - 1) l m (((S.chainComplex (ModuleCat.of R R)).d k (k - 1)).hom a) y +
      (-1 : R) ^ k • degreeAct α k (l - 1) m a (((total M).d l (l - 1)).hom y) := by
  suffices e : ((total M).d (m + 1) m).hom ∘ₗ degreeAct α k l (m + 1) a =
      degreeAct α (k - 1) l m (((S.chainComplex (ModuleCat.of R R)).d k (k - 1)).hom a) +
        (-1 : R) ^ k • degreeAct α k (l - 1) m a ∘ₗ ((total M).d l (l - 1)).hom from congr($e y)
  refine total_ext fun q s hl y => ?_
  rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    degreeAct_incl α h rfl, d_incl _ _ _ _ (by omega), d_chainAct, incl_faceSum_chainAct α h hl,
    d_incl_pred hl, map_add, smul_add, add_assoc, map_smul, smul_smul, ← pow_add]
  congr 2
  rcases s with _ | s
  · rw [(M _⦋q⦌).shape 0 (0 - 1) (by simp)]
    simp
  · rw [degreeAct_incl α (by omega) rfl]

/-- The **action of chains** on the total complex: a simplex acts by shuffles. -/
def totalAction : S.chainComplex (ModuleCat.of R R) ⊗ total M ⟶ total M :=
  pairingHom (fun {k l n} _ => degreeAct α k l n) fun {k l n m} h hm a y => by
    subst hm
    rw [d_degreeAct α h]
    congr 1
    · split_ifs with hk
      · rfl
      · obtain rfl : k = 0 := by omega
        rw [d_chain_zero, map_zero, LinearMap.zero_apply]
    · congr 1
      split_ifs with hl
      · rfl
      · obtain rfl : l = 0 := by omega
        rw [(total M).shape 0 (0 - 1) (by simp)]
        exact map_zero _

theorem pairing_totalAction {k l n : ℕ} (h : k + l = n)
    (a : (S.chainComplex (ModuleCat.of R R)).X k) (y : (total M).X l) :
    pairing (totalAction α) h a y = degreeAct α k l n a y :=
  pairing_pairingHom _ _ h a y

section Associativity

variable (mul : ∀ n : ℕ, S _⦋n⦌ → S _⦋n⦌ → S _⦋n⦌)
  (map_mul : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ τ : S _⦋n⦌),
    S.map θ.op (mul n σ τ) = mul m (S.map θ.op σ) (S.map θ.op τ))
  (act_mul : ∀ (n : ℕ) (σ τ : S _⦋n⦌), α.act _ (mul n σ τ) = α.act _ τ ≫ α.act _ σ)

include act_mul in
theorem chainAct_mul (s : ℕ) {k l q n : ℕ} (h : k + l + q = n)
    (a : (S.chainComplex (ModuleCat.of R R)).X k) (b : (S.chainComplex (ModuleCat.of R R)).X l)
    (y : (M _⦋q⦌).X s) :
    chainAct α s (k + l) q n (pairing (ezHom R mul map_mul) rfl a b) y =
      chainAct α s k (l + q) n a (chainAct α s l q (l + q) b y) := by
  obtain ⟨c, rfl⟩ := evalChain_surjective s q y
  rw [← evalChain_pairing α s h, ← evalChain_pairing α s rfl, ← evalChain_pairing α s (by omega)]
  exact congrArg _ ((assoc_iff _ _ _ _).1 (ezHom_assoc R mul (actSet α s) (actSet α s)
    (actSet α s) map_mul (map_actSet α s) (map_actSet α s) (map_actSet α s) fun n σ τ y =>
      congr((HomologicalComplex.Hom.f $(act_mul n σ τ) s).hom y)) h (by omega) a b c)

include act_mul in
/-- The action of chains is associative when that of simplices is. -/
theorem totalAction_assoc :
    ezHom R mul map_mul ▷ total M ≫ totalAction α =
      (α_ _ _ _).hom ≫ _ ◁ totalAction α ≫ totalAction α := by
  refine (assoc_iff _ _ _ _).2 fun {k l r n} h h' a b z => ?_
  simp only [pairing_totalAction]
  suffices e : degreeAct α (k + l) r n (pairing (ezHom R mul map_mul) rfl a b) =
      degreeAct α k (l + r) n a ∘ₗ degreeAct α l r (l + r) b from congr($e z)
  refine total_ext fun q s hr y => ?_
  rw [LinearMap.comp_apply, degreeAct_incl α h rfl, degreeAct_incl α rfl rfl,
    degreeAct_incl α h' (add_assoc k l q).symm, chainAct_mul α mul map_mul act_mul s rfl]

end Associativity

/-- The action of a vertex, through its degeneracies. -/
def vertexAct (v : S _⦋0⦌) : M ⟶ M where
  app n := α.act n (S.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v)
  naturality m n θ := by
    rw [α.act_map, ← Functor.map_comp_apply]
    rfl

theorem vertexAct_zero (v : S _⦋0⦌) : (vertexAct α v).app (op ⦋0⦌) = α.act _ v := by
  show α.act _ (S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v) = _
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- A vertex acts on the total complex through its degeneracies. -/
theorem pairing_totalAction_vertex (v : S _⦋0⦌) {n : ℕ} (y : (total M).X n) :
    pairing (totalAction α) (zero_add n) (simplexChain R v) y =
      ((mapTotal (vertexAct α v)).f n).hom y := by
  rw [pairing_totalAction]
  suffices e : degreeAct α 0 n n (simplexChain R v) = ((mapTotal (vertexAct α v)).f n).hom from
    congr($e y)
  refine total_ext fun q s hq y => ?_
  rw [degreeAct_incl α (zero_add n) (zero_add q), mapTotal_incl, chainAct, chainLift_simplexChain,
    simplexAct_apply, Finset.powersetCard_zero, Finset.sum_singleton]
  simp only [EZ.sgn, Finset.sum_empty, Finset.range_zero, add_zero, pow_zero, one_smul]
  rw [gop_ext (EZ.bmono ∅) monotone_id (fun x _ => by simp [EZ.lv]), show
    gop q q id monotone_id = 𝟙 _ from gop_id q, op_id, M.map_id, SimplexCategory.eq_const_to_zero
      (gop q 0 _ _)]
  rfl

section Naturality

variable {α} {S' : SSet.{u}} {M' : SimplicialObject (ChainComplex (ModuleCat.{u} R) ℕ)}
  {α' : SimplexAction S' M'} (φ : S ⟶ S') (f : M ⟶ M')
  (H : ∀ n σ, α.act n σ ≫ f.app n = f.app n ≫ α'.act n (φ.app n σ))

include H in
theorem map_chainAct (s k q n : ℕ) (a : (S.chainComplex (ModuleCat.of R R)).X k)
    (y : (M _⦋q⦌).X s) :
    ((f.app (op ⦋n⦌)).f s).hom (chainAct α s k q n a y) =
      chainAct α' s k q n (((SSet.chainComplexMap φ (ModuleCat.of R R)).f k).hom a)
        (((f.app (op ⦋q⦌)).f s).hom y) := by
  suffices e : (chainAct α s k q n).compr₂ ((f.app (op ⦋n⦌)).f s).hom =
      (chainAct α' s k q n).compl₁₂ ((SSet.chainComplexMap φ (ModuleCat.of R R)).f k).hom
        ((f.app (op ⦋q⦌)).f s).hom from congr($e a y)
  refine chain_ext R fun σ => LinearMap.ext fun y => ?_
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, chainAct, chainLift_simplexChain,
    chainComplexMap_simplexChain, simplexAct_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun T _ => congrArg _ ?_
  have e : M.map (gop n q _ (EZ.bmono T)).op ≫
      α.act _ (S.map (gop n k _ (EZ.lv_mono T)).op σ) ≫ f.app _ =
      f.app _ ≫ M'.map (gop n q _ (EZ.bmono T)).op ≫
        α'.act _ (S'.map (gop n k _ (EZ.lv_mono T)).op (φ.app _ σ)) := by
    rw [H, f.naturality_assoc, NatTrans.naturality_apply]
  exact congr((HomologicalComplex.Hom.f $e s).hom y)

include H in
/-- The action of chains is natural. -/
theorem totalAction_naturality :
    totalAction α ≫ mapTotal f =
      (SSet.chainComplexMap φ (ModuleCat.of R R) ⊗ₘ mapTotal f) ≫ totalAction α' := by
  refine pairing_ext fun {k l n} h a y => ?_
  rw [pairing_comp, pairing_tensorHom, pairing_totalAction, pairing_totalAction]
  suffices e : ((mapTotal f).f n).hom ∘ₗ degreeAct α k l n a =
      degreeAct α' k l n (((SSet.chainComplexMap φ (ModuleCat.of R R)).f k).hom a) ∘ₗ
        ((mapTotal f).f l).hom from congr($e y)
  refine total_ext fun q s hl y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, degreeAct_incl α h rfl, mapTotal_incl,
    mapTotal_incl, degreeAct_incl α' h rfl, map_chainAct φ f H]

end Naturality

end FurtherProofs.BlobAction

end
