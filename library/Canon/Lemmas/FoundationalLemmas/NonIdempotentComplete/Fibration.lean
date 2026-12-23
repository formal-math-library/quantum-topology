import Canon.Lemmas.FoundationalLemmas.NonIdempotentComplete.Category
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Data.Finset.Sort

/-!
# Restriction along a linearly split chain map is a Kan fibration

For a chain map `i : X → Y` with a linear retraction, composition with `i` is a Kan fibration of
mapping objects: a horn in the cocycles out of `Y` over a simplex of cocycles out of `X` is
filled by extending the top value through the retraction, and the value on the missing face is
then forced by the differential.  In particular the mapping objects are Kan complexes.

## Main results

* `FoundationalLemmas.DifferentialModules.fibration_sPrecomp`
* `FoundationalLemmas.DifferentialModules.kanComplex_sHom`
-/

open CategoryTheory Simplicial SimplicialCategory Opposite SSet Limits HomotopicalAlgebra
  SSet.modelCategoryQuillen

noncomputable section

namespace FoundationalLemmas.DifferentialModules

attribute [local instance] EvenModule.addCommGroup EvenModule.module
  EvenModule.finiteDimensional

variable {X Y Z : EvenModule}

/-- A simplex read as a cycle. -/
def toCycle {d : SimplexCategoryᵒᵖ} (a : (sHom X Y).obj d) : Cycle X Y d.unop := a

/-- The map of simplices onto a subset of the vertices. -/
def subsetMap {N : ℕ} (S : Finset (Fin (N + 1))) (h : S.Nonempty) :
    (⦋S.card - 1⦌ : SimplexCategory) ⟶ ⦋N⦌ :=
  SimplexCategory.Hom.mk
    (Finset.orderEmbOfFin S (show S.card = S.card - 1 + 1 by
      have := h.card_pos
      omega)).toOrderHom

/-- The image of the map onto a subset is the subset. -/
theorem image_subsetMap {N : ℕ} (S : Finset (Fin (N + 1))) (h : S.Nonempty) :
    Finset.univ.image (subsetMap S h).toOrderHom = S :=
  Finset.image_orderEmbOfFin_univ S (show S.card = S.card - 1 + 1 by have := h.card_pos; omega)

/-- The map onto a subset is injective. -/
theorem injective_subsetMap {N : ℕ} (S : Finset (Fin (N + 1))) (h : S.Nonempty) :
    Function.Injective (subsetMap S h).toOrderHom :=
  RelEmbedding.injective _

/-- The source of the map onto a subset has as many vertices as the subset. -/
theorem card_univ_subsetMap {N : ℕ} (S : Finset (Fin (N + 1))) (h : S.Nonempty) :
    (Finset.univ : Finset (Fin ((⦋S.card - 1⦌ : SimplexCategory).len + 1))).card = S.card := by
  have := h.card_pos
  simp only [Finset.card_univ, Fintype.card_fin, SimplexCategory.len_mk]
  omega

/-- The map onto a subset takes values in it. -/
theorem subsetMap_mem {N : ℕ} (S : Finset (Fin (N + 1))) (h : S.Nonempty)
    (x : Fin ((⦋S.card - 1⦌ : SimplexCategory).len + 1)) : (subsetMap S h).toOrderHom x ∈ S :=
  Finset.orderEmbOfFin_mem S (show S.card = S.card - 1 + 1 by have := h.card_pos; omega) x

variable {N : ℕ} {k : Fin (N + 1 + 1)}

/-- A map of simplices that misses a vertex other than `k` gives a simplex of the horn. -/
def hornSimplex {m : SimplexCategory} (θ : m ⟶ ⦋N + 1⦌)
    (h : insert k (Finset.univ.image θ.toOrderHom) ≠ Finset.univ) :
    (Λ[N + 1, k] : SSet.{0}).obj (op m) :=
  ⟨stdSimplex.objEquiv.symm θ, fun he => h (Finset.eq_univ_of_forall fun j => by
    rcases (Set.eq_univ_iff_forall.1 he) j with ⟨l, hl⟩ | hj
    · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨l, Finset.mem_univ _, hl⟩)
    · exact Finset.mem_insert.2 (Or.inl hj))⟩

variable (g : (Λ[N + 1, k] : SSet.{0}) ⟶ sHom Y Z)

/-- The value of a horn of cocycles on a subset that misses a vertex other than the missing
one. -/
def hornValue : Cochain (Fin (N + 1 + 1)) Y Z := fun S =>
  if h : S.Nonempty ∧ insert k S ≠ Finset.univ then
    (toCycle (g.app _ (hornSimplex (subsetMap S h.1)
      (by rw [image_subsetMap]; exact h.2)))).val Finset.univ
  else 0

/-- The values of a horn on any simplex that lies in it. -/
theorem val_app_hornSimplex_univ {m : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N + 1⦌)
    (h : insert k (Finset.univ.image θ.toOrderHom) ≠ Finset.univ)
    (hθ : Function.Injective θ.toOrderHom) :
    (toCycle (g.app _ (hornSimplex θ h))).val Finset.univ =
      hornValue g (Finset.univ.image θ.toOrderHom) := by
  have hne : (Finset.univ.image θ.toOrderHom).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  rw [hornValue, dif_pos ⟨hne, h⟩]
  have key : ∀ {m' : ℕ} (ψ : (⦋m'⦌ : SimplexCategory) ⟶ ⦋N + 1⦌) (h' : _),
      Function.Injective ψ.toOrderHom →
      Finset.univ.image ψ.toOrderHom = Finset.univ.image θ.toOrderHom →
      (toCycle (g.app _ (hornSimplex θ h))).val Finset.univ =
        (toCycle (g.app _ (hornSimplex ψ h'))).val Finset.univ := by
    intro m' ψ h' hψ e
    obtain rfl : m = m' := by
      have := congrArg Finset.card e
      rw [Finset.card_image_of_injective _ hθ, Finset.card_image_of_injective _ hψ,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at this
      exact (Nat.succ_injective this).symm
    obtain rfl : ψ = θ := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_)
      refine (Finset.orderEmbOfFin_unique (s := Finset.univ.image θ.toOrderHom)
        (by simp [Finset.card_image_of_injective _ hθ]) (fun x => e ▸ Finset.mem_image_of_mem _
          (Finset.mem_univ x)) (ψ.toOrderHom.monotone.strictMono_of_injective hψ)).trans ?_
      exact (Finset.orderEmbOfFin_unique _
        (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x))
        (θ.toOrderHom.monotone.strictMono_of_injective hθ)).symm
    rfl
  exact key _ _ (injective_subsetMap _ _) (image_subsetMap _ _)

/-- The horn values determine the horn. -/
theorem val_app_hornSimplex {m : SimplexCategory} (θ : m ⟶ ⦋N + 1⦌)
    (h : insert k (Finset.univ.image θ.toOrderHom) ≠ Finset.univ) :
    (toCycle (g.app _ (hornSimplex θ h))).val = pull θ.toOrderHom (hornValue g) := by
  funext T
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [Cycle.val_empty, pull_empty]
    exact dif_neg fun h => Finset.not_nonempty_empty h.1
  have hsub : Finset.univ.image (subsetMap T hT ≫ θ).toOrderHom = T.image θ.toOrderHom := by
    rw [show ⇑(subsetMap T hT ≫ θ).toOrderHom = θ.toOrderHom ∘ (subsetMap T hT).toOrderHom from rfl,
      ← Finset.image_image, image_subsetMap]
  have hψ : insert k (Finset.univ.image (subsetMap T hT ≫ θ).toOrderHom) ≠ Finset.univ :=
    fun e => h (Finset.eq_univ_of_forall fun j => by
      have hj := Finset.eq_univ_iff_forall.1 e j
      rw [hsub] at hj
      exact Finset.insert_subset_insert k (Finset.image_subset_image (Finset.subset_univ T)) hj)
  have hnat : (toCycle (g.app _ (hornSimplex (subsetMap T hT ≫ θ) hψ))).val =
      pull (subsetMap T hT).toOrderHom (toCycle (g.app _ (hornSimplex θ h))).val :=
    congrArg (fun a => (toCycle a).val)
      (NatTrans.naturality_apply g (subsetMap T hT).op (hornSimplex θ h))
  have hT' : (toCycle (g.app _ (hornSimplex θ h))).val T =
      (toCycle (g.app _ (hornSimplex (subsetMap T hT ≫ θ) hψ))).val Finset.univ := by
    rw [hnat, pull, image_subsetMap, if_pos]
    exact (card_univ_subsetMap T hT).symm
  rw [hT']
  by_cases hinj : Function.Injective (subsetMap T hT ≫ θ).toOrderHom
  · rw [val_app_hornSimplex_univ g _ hψ hinj, hsub, pull, if_pos]
    rw [← hsub, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact Nat.succ_pred_eq_of_pos hT.card_pos
  · rw [pull, if_neg]
    · obtain ⟨m', hm'⟩ : ∃ m', T.card - 1 = m' + 1 := by
        refine ⟨T.card - 2, ?_⟩
        by_contra hne
        refine hinj fun x y _ => ?_
        have : T.card - 1 = 0 := by omega
        refine Fin.ext ?_
        have := x.isLt
        have := y.isLt
        simp only [SimplexCategory.len_mk] at *
        omega
      have key : ∀ (M : ℕ) (_ : M = m' + 1) (ψ : (⦋M⦌ : SimplexCategory) ⟶ ⦋N + 1⦌) (h' : _),
          ¬ Function.Injective ψ.toOrderHom →
          (toCycle (g.app _ (hornSimplex ψ h'))).val Finset.univ = 0 := by
        rintro M rfl ψ h' hn
        obtain ⟨i, ψ', hi⟩ := SimplexCategory.eq_σ_comp_of_not_injective ψ hn
        subst hi
        have h'' : insert k (Finset.univ.image ψ'.toOrderHom) ≠ Finset.univ := fun e => h' (by
          rw [← e]
          refine congrArg (insert k) ?_
          change Finset.univ.image (ψ'.toOrderHom ∘ (SimplexCategory.σ i).toOrderHom) = _
          rw [← Finset.image_image]
          refine congrArg _ (Finset.image_univ_of_surjective fun a => ⟨i.castSucc.succAbove a, ?_⟩)
          exact Fin.predAbove_succAbove i a)
        have := congrArg (fun a => (toCycle a).val Finset.univ)
          (NatTrans.naturality_apply g (SimplexCategory.σ i).op (hornSimplex ψ' h''))
        refine this.trans (if_neg fun e => ?_)
        have hle := Finset.card_le_univ (Finset.univ.image (SimplexCategory.σ i).toOrderHom)
        have e' : (Finset.univ.image (SimplexCategory.σ i).toOrderHom).card = m' + 1 + 1 :=
          e.trans (by simp [SimplexCategory.len_mk])
        simp only [Fintype.card_fin, SimplexCategory.len_mk] at hle
        omega
      exact key _ hm' _ hψ hinj
    · intro e
      refine hinj fun x y hxy => ?_
      refine injective_subsetMap T hT ?_
      exact Finset.card_image_iff.1 e (subsetMap_mem T hT x) (subsetMap_mem T hT y) hxy

/-- **Composition with a linearly split chain map is a Kan fibration.** -/
theorem fibration_sPrecomp {P Q : EvenModule} (i : P ⟶ Q) (r : Q.carrier →ₗ[ZMod 2] P.carrier)
    (hr : r ∘ₗ linearMap i = LinearMap.id) (R : EvenModule) :
    Fibration (CoherentNerve.sPrecomp i R) := by
  rw [fibration_iff]
  intro A B f hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨N, hN⟩ := hf
  obtain ⟨k⟩ := hN
  refine ⟨fun {g b} sq => ?_⟩
  have hcomm : ∀ {m : SimplexCategory} (θ : m ⟶ ⦋N + 1⦌) (h : _),
      (fun S => (toCycle (g.app _ (hornSimplex (k := k) θ h))).val S ∘ₗ linearMap i) =
        pull θ.toOrderHom (toCycle (SSet.yonedaEquiv b)).val := by
    intro m θ h
    refine (val_sComp_constSimplex_left i _).symm.trans ?_
    refine (congrArg (fun a => (toCycle a).val)
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op m)) (hornSimplex θ h))).trans ?_
    have hb : b.app (op m) (stdSimplex.objEquiv.symm θ) =
        (sHom P R).map θ.op (SSet.yonedaEquiv b) := by
      refine Eq.trans ?_ (NatTrans.naturality_apply b θ.op _)
      exact congrArg (b.app (op m)) (stdSimplex.objEquiv.{0}.injective
        ((stdSimplex.objEquiv.{0}.apply_symm_apply θ).trans (Category.comp_id θ).symm))
    exact congrArg (fun a => (toCycle a).val) hb
  let bv := (toCycle (SSet.yonedaEquiv b)).val
  let U : Finset (Fin (N + 1 + 1)) := Finset.univ
  let B := fun S => hornValue g S
  let top : Q.carrier →ₗ[ZMod 2] R.carrier := bv U ∘ₗ r
  let missing : Q.carrier →ₗ[ZMod 2] R.carrier :=
    R.d ∘ₗ top + top ∘ₗ Q.d + ∑ j ∈ U.erase k, B (U.erase j)
  let y : Cochain (Fin (N + 1 + 1)) Q R := fun S =>
    if S = U then top else if S = U.erase k then missing else B S
  have hU : ∀ S, insert k S ≠ U → y S = B S := fun S h => by
    have h₁ : S ≠ U := fun e => h (by simp [e, U])
    have h₂ : S ≠ U.erase k := fun e => h (by rw [e, Finset.insert_erase (Finset.mem_univ k)])
    simp only [y, if_neg h₁, if_neg h₂]
  have hne : (∅ : Finset (Fin (N + 1 + 1))) ≠ U ∧ (∅ : Finset (Fin (N + 1 + 1))) ≠ U.erase k := by
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> replace e := congrArg Finset.card e <;>
      simp [U] at e
  have hy₀ : y ∅ = 0 := by
    simp only [y, if_neg hne.1, if_neg hne.2]
    exact dif_neg fun h => Finset.not_nonempty_empty h.1
  have herase : ∀ j ∈ U.erase k, insert k (U.erase j) ≠ U := fun j hj e => by
    have := Finset.eq_univ_iff_forall.1 e j
    simp [(Finset.mem_erase.1 hj).1] at this
  -- the filler agrees with the horn
  have hagree : ∀ {m : SimplexCategory} (θ : m ⟶ ⦋N + 1⦌)
      (h : insert k (Finset.univ.image θ.toOrderHom) ≠ Finset.univ),
      pull θ.toOrderHom y = (toCycle (g.app _ (hornSimplex θ h))).val := by
    intro m θ h
    rw [val_app_hornSimplex g θ h]
    funext T
    simp only [pull]
    split_ifs with hT
    · exact hU _ fun e => h (Finset.eq_univ_of_forall fun j =>
        Finset.insert_subset_insert k (Finset.image_subset_image (Finset.subset_univ T))
          (Finset.eq_univ_iff_forall.1 e j))
    · rfl
  have htotal₁ : ∀ S, insert k S ≠ U → total y S = 0 := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hne'
    · simp [total, hy₀]
    have h : insert k (Finset.univ.image (subsetMap S hne').toOrderHom) ≠ Finset.univ := by
      rw [image_subsetMap]; exact hS
    have hc := (toCycle (g.app _ (hornSimplex (subsetMap S hne') h))).total_val Finset.univ
    rw [← hagree _ h, total_pull] at hc
    simp only [pull, image_subsetMap] at hc
    rwa [if_pos] at hc
    exact (card_univ_subsetMap S hne').symm
  have hsum : ∑ j ∈ U.erase k, y (U.erase j) = ∑ j ∈ U.erase k, B (U.erase j) :=
    Finset.sum_congr rfl fun j hj => hU _ (herase j hj)
  have hyk : y (U.erase k) = missing := by
    have : U.erase k ≠ U := fun e => by simpa [U] using congrArg (k ∈ ·) e
    simp only [y, if_neg this, if_true]
  have htotalU : total y U = 0 := by
    have hyU : y U = top := if_pos rfl
    simp only [total]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hsum, hyk, hyU]
    simp only [missing]
    abel_nf
    simp [two_smul, ZModModule.add_self]
  have htotalk : total y (U.erase k) = 0 := by
    have h := total_total y U
    rw [total, htotalU, LinearMap.comp_zero, LinearMap.zero_comp, zero_add, zero_add,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.sum_eq_zero, add_zero] at h
    · exact h
    · exact fun j hj => htotal₁ _ (herase j hj)
  have htotal : ∀ S, total y S = 0 := fun S => by
    by_cases hS : insert k S = U
    · by_cases hk : k ∈ S
      · rw [Finset.insert_eq_of_mem hk] at hS
        exact hS ▸ htotalU
      · rw [show S = U.erase k by rw [← hS, Finset.erase_insert hk]]
        exact htotalk
    · exact htotal₁ S hS
  -- the filler lies over the given simplex
  have hover₁ : ∀ S, insert k S ≠ U → y S ∘ₗ linearMap i = bv S := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hne'
    · rw [hy₀, LinearMap.zero_comp]
      exact ((toCycle (SSet.yonedaEquiv b)).val_empty).symm
    have h : insert k (Finset.univ.image (subsetMap S hne').toOrderHom) ≠ Finset.univ := by
      rw [image_subsetMap]; exact hS
    have hc := congrFun (hcomm _ h) Finset.univ
    dsimp only at hc
    rw [← hagree _ h] at hc
    simp only [pull, image_subsetMap] at hc
    rwa [if_pos, if_pos] at hc <;>
      exact (card_univ_subsetMap S hne').symm
  have hover : ∀ S, y S ∘ₗ linearMap i = bv S := fun S => by
    have htop : y U ∘ₗ linearMap i = bv U := by
      simp only [y, if_true, top, LinearMap.comp_assoc, hr, LinearMap.comp_id]
    by_cases hS : insert k S = U
    · by_cases hk : k ∈ S
      · rw [Finset.insert_eq_of_mem hk] at hS
        exact hS ▸ htop
      · rw [show S = U.erase k by rw [← hS, Finset.erase_insert hk], hyk]
        have hb := (toCycle (SSet.yonedaEquiv b)).total_val U
        rw [total, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hb
        have htop' : top ∘ₗ linearMap i = bv U := by
          rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]
        have e₁ : (R.d ∘ₗ top) ∘ₗ linearMap i = R.d ∘ₗ bv U := by
          rw [LinearMap.comp_assoc, htop']
        have e₂ : (top ∘ₗ Q.d) ∘ₗ linearMap i = bv U ∘ₗ P.d := by
          rw [LinearMap.comp_assoc, d_comp_linearMap, ← LinearMap.comp_assoc, htop']
        have e₃ : (∑ j ∈ U.erase k, B (U.erase j)) ∘ₗ linearMap i =
            ∑ j ∈ U.erase k, bv (U.erase j) := by
          rw [sum_comp]
          exact Finset.sum_congr rfl fun j hj => by
            rw [← hU _ (herase j hj)]
            exact hover₁ _ (herase j hj)
        change (R.d ∘ₗ top + top ∘ₗ Q.d + ∑ j ∈ U.erase k, B (U.erase j)) ∘ₗ linearMap i = _
        rw [LinearMap.add_comp, LinearMap.add_comp, e₁, e₂, e₃]
        refine add_right_cancel (b := bv (U.erase k)) ?_
        rw [ZModModule.add_self, ← hb]
        abel
    · exact hover₁ S hS
  let fill : Cycle Q R ⦋N + 1⦌ := ⟨y, hy₀, htotal⟩
  refine ⟨⟨⟨SSet.yonedaEquiv.symm (show (sHom Q R) _⦋N + 1⦌ from fill), ?_, ?_⟩⟩⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ => ?_
    obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective z
    have h : insert k (Finset.univ.image θ.toOrderHom) ≠ Finset.univ := fun e => by
      refine hz (Set.eq_univ_of_forall fun j => ?_)
      rcases Finset.mem_insert.1 (Finset.eq_univ_iff_forall.1 e j) with hj | hj
      · exact Or.inr hj
      · obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hj
        exact Or.inl ⟨l, hl⟩
    exact Cycle.ext (hagree θ h)
  · refine SSet.yonedaEquiv.injective (Cycle.ext ?_)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (val_sComp_constSimplex_left i _).trans (funext hover)

/-- The module zero. -/
def zero : EvenModule where
  carrier := PUnit
  d := 0
  d_comp_d := rfl
  even_finrank := by rw [Module.finrank_zero_of_subsingleton]; exact Even.zero

/-- There is one simplex of maps out of zero. -/
instance uniqueFromZero (d : SimplexCategoryᵒᵖ) : Unique ((sHom zero Y).obj d) where
  default := ⟨fun _ => 0, rfl, fun S => by simp [total]⟩
  uniq a := Cycle.ext (funext fun S => LinearMap.ext fun x => by
    obtain rfl : x = 0 := Subsingleton.elim (α := PUnit) x 0
    simp)

/-- **The mapping objects are Kan complexes.** -/
theorem kanComplex_sHom (X Y : EvenModule) : KanComplex (sHom X Y) := by
  let i : zero ⟶ X := ofChainMap 0 (by simp)
  have hfib := fibration_sPrecomp i 0 (LinearMap.ext fun x => Subsingleton.elim (α := PUnit) _ _) Y
  have h : IsTerminal (sHom zero Y) := IsTerminal.ofUniqueHom
    (fun S => { app := fun d => ↾fun _ => default,
                naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ =>
                  Subsingleton.elim _ _ })
    fun S φ => SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _
  have : IsIso (terminal.from (sHom zero Y)) :=
    ⟨h.from _, h.hom_ext _ _, terminal.hom_ext _ _⟩
  rw [KanComplex, isFibrant_iff, Subsingleton.elim (terminal.from (sHom X Y))
    (CoherentNerve.sPrecomp i Y ≫ terminal.from (sHom zero Y)), fibration_iff]
  exact J.rlp.comp_mem _ _ ((fibration_iff _).1 hfib) (MorphismProperty.rlp_of_isIso _ _)

end FoundationalLemmas.DifferentialModules

end
