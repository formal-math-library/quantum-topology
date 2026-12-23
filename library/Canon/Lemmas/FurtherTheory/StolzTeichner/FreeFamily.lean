import Canon.Lemmas.FurtherTheory.StolzTeichner.Families

/-!
# Free families

Powers of a family of topological vector spaces, and the free families of finite rank.

## Main definitions

* `FurtherTheory.ModuleSheaf.power V ι`: the family of the sections of `V` indexed by `ι`.
* `FurtherTheory.freeHom`: the map from a free family with given even values at the basis.
* `FurtherTheory.rowMul`, `FurtherTheory.mulColumn`, `FurtherTheory.pairing`, `FurtherTheory.outer`:
  products of row vectors, matrices and column vectors.

## Main results

* `FurtherTheory.isTensor_outer`: the tensor product of column and row vectors is the family of
  matrices.
* `FurtherTheory.existsUnique_pairing_of_balanced`: when matrices may be moved from one vector to the
  other, it is the family of functions.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf

variable {S T : CSManifold.{u}} {ι κ : Type}

namespace ModuleSheaf

/-- The power of a family with a set of indices. -/
def power (V : ModuleSheaf S) (ι : Type) : ModuleSheaf S where
  sections U := ι → V.sections U
  continuous_smul U := by
    let := S.functionsTopology U
    exact continuous_pi fun i => (V.continuous_smul U).comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  parity U := LinearMap.pi fun i => V.parity U ∘ₗ LinearMap.proj i
  parity_parity U x := funext fun i => V.parity_parity U (x i)
  parity_smul U a x := funext fun i => V.parity_smul U a (x i)
  continuous_parity U := continuous_pi fun i => (V.continuous_parity U).comp (continuous_apply i)
  restrict h := LinearMap.pi fun i => V.restrict h ∘ₗ LinearMap.proj i
  restrict_refl U x := funext fun i => V.restrict_refl U (x i)
  restrict_restrict h h' x := funext fun i => V.restrict_restrict h h' (x i)
  restrict_smul h a x := funext fun i => V.restrict_smul h a (x i)
  restrict_parity h x := funext fun i => V.restrict_parity h (x i)
  glue U x hx := by
    choose y hy hu using fun i => V.glue U (fun j => x j i) fun j k => congrFun (hx j k) i
    exact ⟨y, fun j => funext fun i => hy i j,
      fun z hz => funext fun i => hu i (z i) fun j => congrFun (hz j) i⟩
  isInducing_restrict {κ} U := by
    have h := Topology.IsInducing.piMap fun _ : ι => V.isInducing_restrict U
    have hf : ∀ j : κ, Continuous (V.restrict (le_iSup U j)) := fun j =>
      (continuous_apply j).comp (V.isInducing_restrict U).continuous
    exact .of_comp (continuous_pi fun j => continuous_pi fun i => (hf j).comp (continuous_apply i))
      (continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply i).comp (continuous_apply j)) h

/-- The projection of a power to a factor. -/
def projHom (V : ModuleSheaf S) (i : ι) : Hom (.id S) (V.power ι) V :=
  .ofLinear (fun _ => LinearMap.proj i) (fun _ => continuous_apply i) (fun _ _ => rfl)
    fun _ _ => rfl

/-- The inclusion of a factor into a power. -/
def singleHom (V : ModuleSheaf S) [DecidableEq ι] (i : ι) : Hom (.id S) V (V.power ι) :=
  .ofLinear (fun U => LinearMap.single (S.functions U) (fun _ => V.sections U) i)
    (fun U => continuous_single (A := fun _ => V.sections U) i)
    (fun h x => funext fun j =>
      (Pi.apply_single (fun _ => V.restrict h) (fun _ => map_zero _) i x j).symm)
    fun U x => funext fun j =>
      (Pi.apply_single (fun _ => V.parity U) (fun _ => map_zero _) i x j).symm

variable {V V' V₁ V₁' W : ModuleSheaf S}

/-- The bilinear map to a power with given components. -/
def Bilinear.pi (b : ι → Bilinear V V' W) : Bilinear V V' (W.power ι) where
  app U := LinearMap.mk₂ ℂ (fun x y i => (b i).app U x y)
    (fun x x' y => funext fun i => (b i).app U |>.map_add₂ x x' y)
    (fun c x y => funext fun i => (b i).app U |>.map_smul₂ c x y)
    (fun x y y' => funext fun i => map_add ((b i).app U x) y y')
    (fun c x y => funext fun i => map_smul ((b i).app U x) c y)
  continuous U := continuous_pi fun i => (b i).continuous U
  natural h x y := funext fun i => (b i).natural h x y
  app_smul_left U a x y := funext fun i => (b i).app_smul_left U a x y
  app_smul_right_even U a x y h := funext fun i => (b i).app_smul_right_even U a x y h
  app_smul_right_odd U a x y h := funext fun i => (b i).app_smul_right_odd U a x y h
  app_parity U x y := funext fun i => (b i).app_parity U x y

/-- The sum of finitely many bilinear maps. -/
def Bilinear.sum [Fintype ι] (b : ι → Bilinear V V' W) : Bilinear V V' W where
  app U := ∑ i, (b i).app U
  continuous U := by
    simp only [LinearMap.sum_apply]
    exact continuous_finsetSum _ fun i _ => (b i).continuous U
  natural h x y := by simp only [LinearMap.sum_apply, map_sum, (b _).natural]
  app_smul_left U a x y := by
    simp only [LinearMap.sum_apply, Finset.smul_sum, (b _).app_smul_left]
  app_smul_right_even U a x y h := by
    simp only [LinearMap.sum_apply, Finset.smul_sum, (b _).app_smul_right_even U a x y h]
  app_smul_right_odd U a x y h := by
    simp only [LinearMap.sum_apply, Finset.smul_sum, (b _).app_smul_right_odd U a x y h]
  app_parity U x y := by simp only [LinearMap.sum_apply, map_sum, (b _).app_parity]

theorem Bilinear.sum_apply [Fintype ι] (b : ι → Bilinear V V' W) {U} (x : V.sections U)
    (y : V'.sections U) : (Bilinear.sum b).app U x y = ∑ i, (b i).app U x y := by
  simp only [Bilinear.sum, LinearMap.sum_apply]

/-- The sum of finitely many maps of families. -/
def Hom.sum [Fintype ι] (L : ι → Hom (.id S) V W) : Hom (.id S) V W where
  app U := ∑ i, (L i).app U
  continuous U := by
    simp only [AddMonoidHom.coe_finsetSum, Finset.sum_fn]
    exact continuous_finsetSum _ fun i _ => (L i).continuous U
  natural h x := by
    simp only [AddMonoidHom.finsetSum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (L i).natural h x
  app_smul U a x := by simp only [AddMonoidHom.finsetSum_apply, Finset.smul_sum, (L _).app_smul]
  app_parity U x := by simp only [AddMonoidHom.finsetSum_apply, map_sum, (L _).app_parity]

end ModuleSheaf

section Free

variable (S) in
/-- The free family with a basis indexed by `ι`. -/
abbrev freeFamily (ι : Type) : ModuleSheaf S :=
  (functionsSheaf S).power ι

/-- A section of the basis of a free family. -/
def basisSection [DecidableEq ι] (i : ι) : (freeFamily S ι).sections ⊤ :=
  Pi.single i (1 : S.functions ⊤)

theorem parity_basisSection [DecidableEq ι] (i : ι) :
    (freeFamily S ι).parity ⊤ (basisSection i) = basisSection i :=
  ((singleHom (functionsSheaf S) i).app_parity ⊤ (1 : S.functions ⊤)).symm.trans
    (congrArg (Pi.single i) (map_one (S.functions ⊤).parity))

variable {V : ModuleSheaf S}

/-- The map from a free family with given even values at the basis. -/
def freeHom [Fintype ι] (v : ι → V.sections ⊤) (hv : ∀ i, V.parity ⊤ (v i) = v i) :
    Hom (.id S) (freeFamily S ι) V :=
  .sum fun i => (smulHom V (v i) (hv i)).comp (projHom _ i)

theorem freeHom_apply [Fintype ι] (v : ι → V.sections ⊤) (hv : ∀ i, V.parity ⊤ (v i) = v i) {U}
    (x : ι → S.functions U) :
    (freeHom v hv).app U x = ∑ i, x i • V.restrict le_top (v i) :=
  AddMonoidHom.finsetSum_apply _ _ _

theorem hom_free_apply [DecidableEq ι] [Fintype ι] (L : Hom (.id S) (freeFamily S ι) V) {U}
    (x : ι → S.functions U) :
    L.app U x = ∑ i, x i • V.restrict le_top (L.app ⊤ (basisSection i)) := by
  have h : x = ∑ i, (singleHom (functionsSheaf S) i).app U (x i) :=
    (Finset.univ_sum_single x).symm
  conv_lhs => rw [h]
  exact (map_sum (L.app U) _ _).trans
    (Finset.sum_congr rfl fun i _ => hom_apply (L.comp (singleHom _ i)) (x i))

theorem bilinear_free_apply [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    (b : Bilinear (freeFamily S ι) (freeFamily S κ) V) {U} (x : ι → S.functions U)
    (y : κ → S.functions U) : b.app U x y = ∑ i, ∑ j,
      (x i * y j) • V.restrict le_top (b.app ⊤ (basisSection i) (basisSection j)) := by
  have hx : x = ∑ i, (singleHom (functionsSheaf S) i).app U (x i) :=
    (Finset.univ_sum_single x).symm
  have hy : y = ∑ i, (singleHom (functionsSheaf S) i).app U (y i) :=
    (Finset.univ_sum_single y).symm
  conv_lhs => rw [hx, hy]
  refine ((b.app U).map_sum₂ _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (map_sum (b.app U _) _ _).trans (Finset.sum_congr rfl fun j _ =>
    bilinear_apply (b.precomp (singleHom _ i) (singleHom _ j)) U (x i) (y j))

/-- The product of a row vector and a column vector. -/
def pairing [Fintype ι] : Bilinear (freeFamily S ι) (freeFamily S ι) (functionsSheaf S) :=
  .sum fun i => (mulBilinear S).precomp (projHom _ i) (projHom _ i)

/-- The product of a row vector and a matrix. -/
def rowMul [Fintype ι] : Bilinear (freeFamily S ι) (freeFamily S (ι × κ)) (freeFamily S κ) :=
  .pi fun j => .sum fun i => (mulBilinear S).precomp (projHom _ i) (projHom _ (i, j))

/-- The product of a matrix and a column vector. -/
def mulColumn [Fintype κ] : Bilinear (freeFamily S (ι × κ)) (freeFamily S κ) (freeFamily S ι) :=
  .pi fun i => .sum fun j => (mulBilinear S).precomp (projHom _ (i, j)) (projHom _ j)

/-- The product of a column vector and a row vector. -/
def outer : Bilinear (freeFamily S ι) (freeFamily S κ) (freeFamily S (ι × κ)) :=
  .pi fun p => (mulBilinear S).precomp (projHom _ p.1) (projHom _ p.2)

theorem pairing_apply [Fintype ι] {U} (x y : ι → S.functions U) :
    pairing.app U x y = ∑ i, x i * y i :=
  Bilinear.sum_apply (V := freeFamily S ι) (V' := freeFamily S ι) _ x y

theorem rowMul_apply [Fintype ι] {U} (x : ι → S.functions U) (a : ι × κ → S.functions U) (j : κ) :
    rowMul.app U x a j = ∑ i, x i * a (i, j) :=
  Bilinear.sum_apply (V := freeFamily S ι) (V' := freeFamily S (ι × κ)) _ x a

theorem mulColumn_apply [Fintype κ] {U} (a : ι × κ → S.functions U) (y : κ → S.functions U)
    (i : ι) : mulColumn.app U a y i = ∑ j, a (i, j) * y j :=
  Bilinear.sum_apply (V := freeFamily S (ι × κ)) (V' := freeFamily S κ) _ a y

theorem hom_free_ext [DecidableEq ι] [Fintype ι] {L L' : Hom (.id S) (freeFamily S ι) V}
    (h : ∀ i, L.app ⊤ (basisSection i) = L'.app ⊤ (basisSection i)) : L = L' :=
  Hom.ext_app fun _ x => (hom_free_apply L x).trans
    ((Finset.sum_congr rfl fun i _ => by rw [h]).trans (hom_free_apply L' x).symm)

theorem outer_basisSection [DecidableEq ι] [DecidableEq κ] (p : ι × κ) :
    outer.app ⊤ (basisSection p.1) (basisSection p.2) =
      (basisSection p : (freeFamily S (ι × κ)).sections ⊤) := funext fun r => by
  change (Pi.single p.1 (1 : S.functions ⊤) : ι → S.functions ⊤) r.1 *
    (Pi.single p.2 (1 : S.functions ⊤) : κ → S.functions ⊤) r.2 =
      (Pi.single p (1 : S.functions ⊤) : ι × κ → S.functions ⊤) r
  by_cases h₁ : r.1 = p.1 <;> by_cases h₂ : r.2 = p.2 <;>
    simp [Pi.single_apply, Prod.ext_iff, h₁, h₂]

theorem rowMul_basisSection [DecidableEq ι] [DecidableEq κ] [Fintype ι] (i : ι) (j : κ) :
    rowMul.app ⊤ (basisSection i) (basisSection (i, j)) =
      (basisSection j : (freeFamily S κ).sections ⊤) := funext fun r => by
  refine (rowMul_apply _ _ r).trans ?_
  change ∑ l, (Pi.single i (1 : S.functions ⊤) : ι → S.functions ⊤) l *
    (Pi.single (i, j) (1 : S.functions ⊤) : ι × κ → S.functions ⊤) (l, r) =
      (Pi.single j (1 : S.functions ⊤) : κ → S.functions ⊤) r
  by_cases h : r = j <;> simp [Pi.single_apply, h]

theorem mulColumn_basisSection [DecidableEq ι] [DecidableEq κ] [Fintype κ] (i : ι) (j k : κ) :
    mulColumn.app ⊤ (basisSection (i, j)) (basisSection k) =
      if j = k then (basisSection i : (freeFamily S ι).sections ⊤) else 0 := funext fun r => by
  refine (mulColumn_apply _ _ r).trans ?_
  change ∑ l, (Pi.single (i, j) (1 : S.functions ⊤) : ι × κ → S.functions ⊤) (r, l) *
    (Pi.single k (1 : S.functions ⊤) : κ → S.functions ⊤) l = _
  by_cases h : j = k
  · subst h
    rw [if_pos rfl]
    change _ = (Pi.single i (1 : S.functions ⊤) : ι → S.functions ⊤) r
    by_cases hr : r = i <;> simp [Pi.single_apply, hr]
  · rw [if_neg h]
    change _ = (0 : S.functions ⊤)
    simp [Pi.single_apply, Ne.symm h]

theorem isTensor_outer [Fintype ι] [Fintype κ] :
    (outer : Bilinear (freeFamily S ι) (freeFamily S κ) _).IsTensor := by
  classical
  intro W b
  have hp : ∀ p : ι × κ, W.parity ⊤ (b.app ⊤ (basisSection p.1) (basisSection p.2)) =
      b.app ⊤ (basisSection p.1) (basisSection p.2) := fun p =>
    (b.app_parity ⊤ _ _).trans
      (congrArg₂ (b.app ⊤ · ·) (parity_basisSection p.1) (parity_basisSection p.2))
  have hL : ∀ U x y, (freeHom _ hp).app U (outer.app U x y) = b.app U x y := fun U x y =>
    ((freeHom_apply _ hp _).trans (Fintype.sum_prod_type _)).trans (bilinear_free_apply b x y).symm
  refine ⟨freeHom _ hp, hL, fun L hL' => hom_free_ext fun p => ?_⟩
  rw [← outer_basisSection, hL, hL']

/-- Matrices may be moved from a row vector to a column vector. -/
theorem pairing_rowMul [Fintype ι] [Fintype κ] {U} (x : ι → S.functions U)
    (a : ι × κ → S.functions U) (y : κ → S.functions U) :
    pairing.app U (rowMul.app U x a) y = pairing.app U x (mulColumn.app U a y) := by
  refine (pairing_apply _ y).trans (Eq.trans ?_ (pairing_apply x _).symm)
  simp only [rowMul_apply, mulColumn_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem existsUnique_pairing_of_balanced [Fintype ι] [Nonempty ι]
    (b : Bilinear (freeFamily S ι) (freeFamily S ι) V)
    (hb : ∀ U x a y, b.app U (rowMul.app U x a) y = b.app U x (mulColumn.app U a y)) :
    ∃! L : Hom (.id S) (functionsSheaf S) V,
      ∀ U x y, L.app U (pairing.app U x y) = b.app U x y := by
  classical
  obtain ⟨o⟩ := ‹Nonempty ι›
  let v := b.app ⊤ (basisSection o) (basisSection o)
  have hv : V.parity ⊤ v = v := (b.app_parity ⊤ _ _).trans
    (congrArg₂ (b.app ⊤ · ·) (parity_basisSection o) (parity_basisSection o))
  have key : ∀ i j : ι, b.app ⊤ (basisSection i) (basisSection j) = if i = j then v else 0 := by
    intro i j
    rw [← rowMul_basisSection o i, hb, mulColumn_basisSection]
    split_ifs with h
    · rfl
    · exact map_zero (b.app ⊤ _)
  have h1 : pairing.app ⊤ (basisSection o) (basisSection o) = (1 : S.functions ⊤) := by
    refine (pairing_apply _ _).trans ?_
    change ∑ i, (Pi.single o (1 : S.functions ⊤) : ι → S.functions ⊤) i *
      (Pi.single o (1 : S.functions ⊤) : ι → S.functions ⊤) i = 1
    simp [Pi.single_apply]
  refine ⟨smulHom V v hv, fun U x y => ?_, fun L hL => hom_ext ?_⟩
  · refine ((congrArg (fun c : S.functions U => c • V.restrict (le_top : U ≤ ⊤) v)
      (pairing_apply x y)).trans ?_).trans (bilinear_free_apply b x y).symm
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [key, apply_ite (V.restrict _), map_zero, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  · rw [smulHom_one, ← h1]
    exact hL ⊤ _ _

end Free

end FurtherTheory

end
