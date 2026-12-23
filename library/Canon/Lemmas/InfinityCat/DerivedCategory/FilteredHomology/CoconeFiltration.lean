import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.DiagramCocone
import Mathlib.Tactic.Abel

/-!
# Cycles out of a universal apex, column by column

Morphisms out of the apex of a universal cocone on a diagram in a differential graded nerve are
families on the legs, filtered by the dimension of the simplices.  The differential induces on
the columns the alternating sum over faces, the face that omits the first vertex read through the
edge to the second one.  If cycles on the vertices are boundaries and the higher columns are exact
up to boundaries, then every cycle of degree `0` out of the apex is a boundary.

## Main definitions and results

* `InfinityCat.DGNerve.TopCocone.cob`: the map induced on the columns.
* `InfinityCat.DGNerve.TopCocone.IsUniversal.exists_eq_d`: the criterion.
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- Morphisms out of equal objects. -/
def castDom {U U' : C} (h : U = U') {V : C} {p : ℤ} :
    (hom (k := k) U V).X p →ₗ[k] (hom (k := k) U' V).X p :=
  h ▸ LinearMap.id

/-- A morphism out of an equal object corresponds to the morphism. -/
theorem castDom_heq {U U' : C} (h : U = U') {V : C} {p : ℤ} (x : (hom (k := k) U V).X p) :
    HEq (castDom (k := k) h x) x := by
  subst h; rfl

/-- Composing with the differential of a value. -/
theorem comp_d_valueAt {N m : ℕ} (y : Simplex k C N) {i j : Fin (N + 1)} {T V : C}
    (hj : y.obj j = T) {c : Fin (m + 1) → Fin (N + 1)} (h : IsChain i j c) (r n : ℤ)
    (hn : r + (m : ℤ) = n) (ψ : (hom (k := k) T V).X r) :
    comp (k := k) r m n hn ψ (((hom (k := k) (y.obj i) T).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom
        (y.valueAt (m + 1) rfl hj c)) =
      ∑ t : Fin (m + 1), ((m + 1 - t : ℕ) : ℤ).negOnePow •
        (comp (k := k) r m n hn ψ (y.valueAt m rfl hj (c ∘ t.succAbove)) -
          comp (k := k) (r + ((m - t : ℕ) : ℤ)) ((t : ℕ) : ℤ) n (by omega)
            (comp (k := k) r ((m - t : ℕ) : ℤ) (r + ((m - t : ℕ) : ℤ)) rfl ψ
              (y.valueAt (m - t) rfl hj (upperPiece c t)))
            (y.rawValue (t : ℕ) i (c t) (lowerPiece c t))) := by
  subst hj
  have e : ((hom (k := k) (y.obj i) (y.obj j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom
      (y.rawValue (m + 1) i j c) = rhs y.rawValue m i j c := y.boundaryEq_rawValue h
  refine (congrArg (comp (k := k) r m n hn ψ) e).trans ?_
  simp only [rhs, two, map_sum, Units.smul_def, map_zsmul, map_sub]
  refine Finset.sum_congr rfl fun t _ => congrArg _ (congrArg₂ (· - ·) rfl ?_)
  exact (EnrichedDGCategory.assoc (k := k) _ _ _ _ _ _ _ _ (by omega) _ _ _ _).symm

namespace TopCocone

variable {K : SSet.{max u v}} {q : K ⟶ dgNerve k C} {T : C} (c : TopCocone q T)

/-- The first vertex of a face. -/
theorem obj_face {a m : ℕ} (κ : K _⦋a⦌) (f : Fin (m + 1) →o Fin (a + 1)) :
    (c.simplex (K.map (X := op ⦋a⦌) (Y := op ⦋m⦌) (SimplexCategory.mkHom f).op κ)).obj 0 =
      (c.simplex κ).obj (f 0).castSucc := by
  rw [← c.map_extendLast f κ]
  exact congrArg (c.simplex κ).obj (extendLast_castSucc f 0)

/-- The values on tuples ending at the apex are the legs of the faces. -/
theorem valueAt_heq_leg {a m : ℕ} (κ : K _⦋a⦌) (f : Fin (m + 1) →o Fin (a + 1))
    {i : Fin (a + 1 + 1)} (hi : (f 0).castSucc = i) {e : Fin m → Fin (a + 1 + 1)}
    (he : ∀ t : Fin m, (f t.succ).castSucc = e t) :
    HEq ((c.simplex κ).valueAt m (i := i) rfl (c.last κ) e)
      (c.leg (K.map (X := op ⦋a⦌) (Y := op ⦋m⦌) (SimplexCategory.mkHom f).op κ)) := by
  refine (valueAt_heq _ _ _ _).trans (HEq.symm ((valueAt_heq _ _ _ _).trans ?_))
  refine (rawValue_heq (c.map_extendLast f κ).symm rfl rfl rfl fun _ => rfl).trans ?_
  refine (heq_of_eq (rawValue_map _ _ (isChain_midChain m))).trans ?_
  refine rawValue_heq rfl rfl ((extendLast_castSucc f 0).trans hi) (extendLast_last f) fun t => ?_
  exact (congrArg (extendLast f) (Fin.ext rfl : midChain m t = t.succ.castSucc)).trans
    ((extendLast_castSucc f _).trans (he t))

/-- The face omitting a vertex other than the first keeps the first vertex. -/
theorem obj_face_succ {a : ℕ} (κ : K _⦋a + 1⦌) (t : Fin (a + 1)) :
    (c.simplex (K.δ t.succ κ)).obj 0 = (c.simplex κ).obj 0 :=
  (c.obj_face κ (SimplexCategory.δ t.succ).toOrderHom).trans
    (congrArg (c.simplex κ).obj (congrArg Fin.castSucc (Fin.succ_succAbove_zero t)))

/-- The face omitting the first vertex begins at the second. -/
theorem obj_face_zero {a : ℕ} (κ : K _⦋a + 1⦌) :
    (c.simplex (K.δ 0 κ)).obj 0 = (c.simplex κ).obj (midChain (a + 1) 0) :=
  (c.obj_face κ (SimplexCategory.δ (0 : Fin (a + 1 + 1))).toOrderHom).trans
    (congrArg (c.simplex κ).obj (Fin.ext rfl))

/-- The edge from the first vertex to the second. -/
def firstEdge {a : ℕ} (κ : K _⦋a + 1⦌) :
    (hom (k := k) ((c.simplex κ).obj 0) ((c.simplex κ).obj (midChain (a + 1) 0))).X ((0 : ℕ) : ℤ) :=
  (c.simplex κ).rawValue 0 0 (midChain (a + 1) 0) (lowerPiece (midChain (a + 1)) 0)

/-- The alternating sum over the faces of a family on the simplices of one dimension, the face
omitting the first vertex read through the edge to the second. -/
def cob {a : ℕ} {V : C} {p : ℤ}
    (Φ : ∀ l : K _⦋a⦌, (hom (k := k) ((c.simplex l).obj 0) V).X p) (κ : K _⦋a + 1⦌) :
    (hom (k := k) ((c.simplex κ).obj 0) V).X p :=
  (∑ t : Fin (a + 1), ((a + 1 - t : ℕ) : ℤ).negOnePow •
      castDom (k := k) (c.obj_face_succ κ t) (Φ (K.δ t.succ κ))) -
    ((a + 1 : ℕ) : ℤ).negOnePow • comp (k := k) p ((0 : ℕ) : ℤ) p (by simp)
      (castDom (k := k) (c.obj_face_zero κ) (Φ (K.δ 0 κ))) (c.firstEdge κ)

/-- The alternating sum of the zero family. -/
theorem cob_eq_zero {a : ℕ} {V : C} {p : ℤ}
    {Φ : ∀ l : K _⦋a⦌, (hom (k := k) ((c.simplex l).obj 0) V).X p} (hΦ : ∀ l, Φ l = 0)
    (κ : K _⦋a + 1⦌) : c.cob Φ κ = 0 := by
  simp [cob, hΦ]

/-- The composite with the legs vanishes below a dimension. -/
def VanishesBelow {V : C} {r : ℤ} (ψ : (hom (k := k) T V).X r) (a : ℕ) : Prop :=
  ∀ (b : ℕ) (l : K _⦋b⦌), b < a → ∀ (n : ℤ) (hn : r + (b : ℤ) = n),
    comp (k := k) r b n hn ψ (c.leg l) = 0

variable {c} {V : C} {r : ℤ}

/-- Vanishing below a dimension gives it below a smaller one. -/
theorem VanishesBelow.mono {ψ : (hom (k := k) T V).X r} {a b : ℕ} (h : c.VanishesBelow ψ a)
    (hb : b ≤ a) : c.VanishesBelow ψ b :=
  fun _ l hl => h _ l (hl.trans_le hb)

/-- A morphism vanishing below a dimension composes with the differential of a leg one dimension
higher to the alternating sum of its composites with the legs. -/
theorem VanishesBelow.comp_d_leg {ψ : (hom (k := k) T V).X r} {a : ℕ} (h : c.VanishesBelow ψ a)
    (κ : K _⦋a + 1⦌) (n : ℤ) (hn : r + (a : ℤ) = n) :
    comp (k := k) r a n hn ψ
        (((hom (k := k) ((c.simplex κ).obj 0) T).d ((a + 1 : ℕ) : ℤ) (a : ℤ)).hom (c.leg κ)) =
      c.cob (fun l => comp (k := k) r a n hn ψ (c.leg l)) κ := by
  refine (comp_d_valueAt (c.simplex κ) (c.last κ) (isChain_midChain (a + 1)) r n hn ψ).trans ?_
  unfold cob
  simp only [smul_sub, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun t _ => congrArg _ ?_) ?_
  · refine eq_of_heq (HEq.trans ?_ (castDom_heq _ _).symm)
    refine comp_heq (c.obj_face_succ κ t).symm rfl rfl rfl rfl _ _ HEq.rfl
      (c.valueAt_heq_leg κ (SimplexCategory.δ t.succ).toOrderHom
        (congrArg Fin.castSucc (Fin.succ_succAbove_zero t)) fun s => Fin.ext ?_)
    show (t.succ.succAbove s.succ).val = (t.succAbove s).val + 1
    rw [Fin.succ_succAbove_succ]
    rfl
  · refine (Fintype.sum_eq_single (0 : Fin (a + 1)) fun t ht => ?_).trans (congrArg _ ?_)
    · have ht0 : 0 < (t : ℕ) := Nat.pos_of_ne_zero fun e => ht (Fin.ext e)
      refine smul_eq_zero_of_right _ ?_
      let f : Fin (a - t + 1) →o Fin (a + 1 + 1) :=
        ⟨fun s => ⟨(t : ℕ) + 1 + s, by omega⟩, fun _ _ e => Fin.mk_le_mk.2 (Nat.add_le_add_left e _)⟩
      have e : comp (k := k) r ((a - t : ℕ) : ℤ) (r + ((a - t : ℕ) : ℤ)) rfl ψ
          ((c.simplex κ).valueAt (a - t) rfl (c.last κ) (upperPiece (midChain (a + 1)) t)) = 0 :=
        eq_of_heq ((comp_heq (c.obj_face κ f).symm rfl rfl rfl rfl _ rfl HEq.rfl
          (c.valueAt_heq_leg κ f (i := midChain (a + 1) t) (Fin.ext rfl) fun s => Fin.ext rfl)).trans
          ((heq_of_eq (h _ _ (by omega) _ rfl)).trans (zero_heq (c.obj_face κ f) rfl rfl)))
      refine (congrArg (fun z => comp (k := k) (r + ((a - t : ℕ) : ℤ)) ((t : ℕ) : ℤ) n (by omega) z _)
        e).trans ?_
      exact LinearMap.congr_fun (map_zero _) _
    · refine eq_of_heq (comp_heq rfl rfl rfl hn rfl _ _ (HEq.trans ?_ (castDom_heq _ _).symm)
        HEq.rfl)
      exact comp_heq (c.obj_face_zero κ).symm rfl rfl rfl rfl _ _ HEq.rfl
        (c.valueAt_heq_leg κ (SimplexCategory.δ (0 : Fin (a + 1 + 1))).toOrderHom (Fin.ext rfl)
          fun s => Fin.ext (show (s : ℕ) + 1 + 1 = 0 + 1 + (s : ℕ) + 1 by omega))

/-- The differential of the leg of a vertex vanishes. -/
theorem d_leg_zero (κ : K _⦋0⦌) :
    ((hom (k := k) ((c.simplex κ).obj 0) T).d ((0 : ℕ) : ℤ) (-1)).hom (c.leg κ) = 0 :=
  eq_of_heq ((d_heq rfl (c.last κ).symm _ _ (valueAt_heq _ _ _ _)).trans
    ((heq_of_eq ((c.simplex κ).boundaryEq_rawValue (isChain_midChain 0))).trans
      (zero_heq rfl (c.last κ) rfl)))

/-- The composite with the differential of a leg vanishes if those with lower legs do. -/
theorem VanishesBelow.comp_d_leg_eq_zero {ψ : (hom (k := k) T V).X r} {a : ℕ}
    (h : c.VanishesBelow ψ a) (κ : K _⦋a⦌) (p n : ℤ) (hp : p + 1 = a) (hn : r + p = n) :
    comp (k := k) r p n hn ψ
        (((hom (k := k) ((c.simplex κ).obj 0) T).d (a : ℤ) p).hom (c.leg κ)) = 0 := by
  cases a with
  | zero =>
    obtain rfl : p = -1 := by omega
    exact (congrArg _ (d_leg_zero κ)).trans (map_zero _)
  | succ a =>
    obtain rfl : p = (a : ℤ) := by omega
    rw [(h.mono a.le_succ).comp_d_leg κ n hn]
    exact c.cob_eq_zero (fun l => h a l (Nat.lt_succ_self a) n hn) κ

/-- The leg of a degenerate simplex vanishes. -/
theorem leg_eq_zero {a : ℕ} (κ : K _⦋a⦌) (h : κ ∈ K.degenerate a) : c.leg κ = 0 := by
  cases a with
  | zero => simp at h
  | succ a =>
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at h
    obtain ⟨j, l, rfl⟩ := h
    let f := (SimplexCategory.σ j).toOrderHom
    refine eq_of_heq ((valueAt_heq _ _ _ _).trans ?_)
    refine (rawValue_heq (c.map_extendLast f l).symm rfl rfl rfl fun _ => rfl).trans ?_
    refine (heq_of_eq (rawValue_map _ _ (isChain_midChain (a + 1)))).trans ?_
    have hns : ¬ IsStrictChain (extendLast f 0) (extendLast f (Fin.last _))
        (extendLast f ∘ midChain (a + 1)) := fun hs => by
      have h' : ∀ w : Fin (a + 1 + 1), extendLast f w.castSucc = (j.predAbove w).castSucc :=
        extendLast_castSucc f
      have hmid : ∀ t : Fin (a + 1), midChain (a + 1) t = t.succ.castSucc := fun t => Fin.ext rfl
      have hsame : extendLast f j.castSucc.castSucc = extendLast f j.succ.castSucc := by
        rw [h', h', Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · have := hs.left_lt 0
        rw [Function.comp_apply, hmid] at this
        exact this.ne hsame
      · have := hs.strictMono (Fin.castSucc_lt_succ (i := i))
        rw [Function.comp_apply, Function.comp_apply, hmid, hmid] at this
        exact this.ne (((congrArg (extendLast f) (Fin.ext rfl)).trans hsame).trans
          (congrArg (extendLast f) (Fin.ext rfl)))
    refine (heq_of_eq ((c.simplex l).valueAt_eq_zero (i := extendLast f 0)
      (j := extendLast f (Fin.last _)) rfl rfl (.inr (Nat.succ_ne_zero a)) hns)).trans ?_
    refine zero_heq ?_ ((congrArg (c.simplex l).obj (extendLast_last f)).trans (c.last l)) rfl
    exact congrFun (congrArg Simplex.obj (c.map_extendLast f l)) 0

variable {P : Set C}

/-- The differential of a morphism of degree one, composed with a leg. -/
theorem comp_d_eq {η : (hom (k := k) T V).X 1} {a : ℕ} (κ : K _⦋a⦌) (n p : ℤ)
    (hn : 1 + (a : ℤ) = n) (hp : p + 1 = a) :
    comp (k := k) 0 a (a : ℤ) (zero_add _) (((hom (k := k) T V).d 1 0).hom η) (c.leg κ) =
      ((hom (k := k) ((c.simplex κ).obj 0) V).d n a).hom (comp (k := k) 1 a n hn η (c.leg κ)) +
        comp (k := k) 1 p (a : ℤ) (by omega) η
          (((hom (k := k) ((c.simplex κ).obj 0) T).d (a : ℤ) p).hom (c.leg κ)) := by
  rw [leibniz (k := k) 1 a n 0 p a hn (zero_add 1) hp (by omega), Int.negOnePow_one,
    Units.neg_smul, one_smul]
  abel

/-- The differential of a morphism vanishing below a dimension does. -/
theorem VanishesBelow.d {η : (hom (k := k) T V).X 1} {a : ℕ} (h : c.VanishesBelow η a) :
    c.VanishesBelow (((hom (k := k) T V).d 1 0).hom η) a := fun b l hb n hn => by
  obtain rfl : n = (b : ℤ) := by omega
  rw [comp_d_eq l (1 + b) ((b : ℤ) - 1) rfl (by omega), h b l hb _ rfl, map_zero, zero_add,
    (h.mono hb.le).comp_d_leg_eq_zero]
  omega

/-- Families give morphisms of degree one out of a universal apex. -/
theorem IsUniversal.exists_comp_one_eq (hc : c.IsUniversal P) (hV : V ∈ P)
    (φ : ∀ (b : ℕ) (l : K _⦋b⦌) (n : ℤ), 1 + (b : ℤ) = n →
      (hom (k := k) ((c.simplex l).obj 0) V).X n)
    (hφ : ∀ b l n hn, l ∈ K.degenerate b → φ b l n hn = 0) :
    ∃ η : (hom (k := k) T V).X 1, ∀ (b : ℕ) (l : K _⦋b⦌) (n : ℤ) (hn : 1 + (b : ℤ) = n),
      comp (k := k) 1 b n hn η (c.leg l) = φ b l n hn := by
  obtain ⟨η, hη⟩ := hc.exists_comp_eq hV 1 (fun b l => φ b l ((1 + b : ℕ) : ℤ) (by omega))
    fun b l hl => hφ b l _ _ hl
  refine ⟨η, fun b l n hn => ?_⟩
  obtain rfl : n = ((1 + b : ℕ) : ℤ) := by omega
  exact hη b l

/-- Column exactness in dimension `a + 1`: a family of cycles whose alternating sum is made of
boundaries is an alternating sum of cycles, up to boundaries. -/
def IsExactColumn (c : TopCocone q T) (V : C) (a : ℕ) : Prop :=
  ∀ Φ : ∀ l : K _⦋a + 1⦌, (hom (k := k) ((c.simplex l).obj 0) V).X ((a + 1 : ℕ) : ℤ),
    (∀ l, l ∈ K.degenerate (a + 1) → Φ l = 0) →
    (∀ l, ((hom (k := k) ((c.simplex l).obj 0) V).d ((a + 1 : ℕ) : ℤ) (a : ℤ)).hom (Φ l) = 0) →
    (∀ κ : K _⦋a + 1 + 1⦌, ∃ h,
      ((hom (k := k) ((c.simplex κ).obj 0) V).d ((a + 1 + 1 : ℕ) : ℤ) ((a + 1 : ℕ) : ℤ)).hom h =
        c.cob Φ κ) →
    ∃ Θ : ∀ l : K _⦋a⦌, (hom (k := k) ((c.simplex l).obj 0) V).X ((a + 1 : ℕ) : ℤ),
      (∀ l, l ∈ K.degenerate a → Θ l = 0) ∧
      (∀ l, ((hom (k := k) ((c.simplex l).obj 0) V).d ((a + 1 : ℕ) : ℤ) (a : ℤ)).hom (Θ l) = 0) ∧
      ∀ κ, κ ∈ K.nonDegenerate (a + 1) → ∃ h,
        ((hom (k := k) ((c.simplex κ).obj 0) V).d ((a + 1 + 1 : ℕ) : ℤ) ((a + 1 : ℕ) : ℤ)).hom h =
          Φ κ - c.cob Θ κ

variable (hc : c.IsUniversal P) (hV : V ∈ P) {ψ : (hom (k := k) T V).X 0}
  (hψ : ((hom (k := k) T V).d 0 (-1)).hom ψ = 0)

include hψ in
/-- The differential of the composite of a cycle with a leg. -/
theorem d_comp_leg {a : ℕ} (κ : K _⦋a⦌) (p : ℤ) (hp : p + 1 = a) :
    ((hom (k := k) ((c.simplex κ).obj 0) V).d (a : ℤ) p).hom
        (comp (k := k) 0 a (a : ℤ) (zero_add _) ψ (c.leg κ)) =
      comp (k := k) 0 p p (zero_add p) ψ
        (((hom (k := k) ((c.simplex κ).obj 0) T).d (a : ℤ) p).hom (c.leg κ)) := by
  rw [leibniz (k := k) 0 a a (-1) p p (zero_add _) (by norm_num) hp hp, hψ, map_zero,
    LinearMap.zero_apply, zero_add, Int.negOnePow_zero, one_smul]

include hc hV hψ

/-- A cycle vanishing on the legs below a dimension is moved by a boundary to one vanishing on
those of this dimension too. -/
theorem exists_step (hcol : ∀ a, IsExactColumn c V a) {a : ℕ} (h : c.VanishesBelow ψ a)
    (h₀ : a = 0 → ∀ l : K _⦋0⦌, ∃ x, ((hom (k := k) ((c.simplex l).obj 0) V).d 1 0).hom x =
      comp (k := k) 0 0 0 rfl ψ (c.leg l)) : ∃ η : (hom (k := k) T V).X 1, c.VanishesBelow η (a - 1) ∧
      c.VanishesBelow (ψ - ((hom (k := k) T V).d 1 0).hom η) (a + 1) := by
  classical
  suffices hs : ∃ η : (hom (k := k) T V).X 1, c.VanishesBelow η (a - 1) ∧
      c.VanishesBelow (((hom (k := k) T V).d 1 0).hom η) a ∧
      ∀ κ : K _⦋a⦌, κ ∈ K.nonDegenerate a →
        comp (k := k) 0 a (a : ℤ) (zero_add _) (((hom (k := k) T V).d 1 0).hom η) (c.leg κ) =
          comp (k := k) 0 a (a : ℤ) (zero_add _) ψ (c.leg κ) by
    obtain ⟨η, hη, hlow, heq⟩ := hs
    refine ⟨η, hη, fun b l hb n hn => ?_⟩
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hb) with hb | rfl
    · rw [h b l hb, hlow b l hb]
    · by_cases hl : l ∈ K.nonDegenerate b
      · obtain rfl : n = (b : ℤ) := by omega
        exact (heq l hl).symm
      · rw [leg_eq_zero l ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).2 hl), map_zero,
          map_zero]
  cases a with
  | zero =>
    choose x hx using h₀ rfl
    obtain ⟨η, hη⟩ := hc.exists_comp_one_eq hV
      (fun b l n hn => match b, l, hn with
        | 0, l, hn => (show (1 : ℤ) = n by omega) ▸ x l
        | _ + 1, _, _ => 0)
      (fun b l n hn hl => by cases b with
        | zero => simp at hl
        | succ b => rfl)
    refine ⟨η, fun b _ hb => absurd hb (Nat.not_lt_zero b),
      fun b _ hb => absurd hb (Nat.not_lt_zero b), fun κ _ => ?_⟩
    rw [comp_d_eq κ 1 (-1) (by norm_num) (by norm_num), hη 0 κ 1,
      VanishesBelow.comp_d_leg_eq_zero (fun b _ hb => absurd hb (Nat.not_lt_zero b)) κ (-1) _
        (by norm_num), add_zero]
    exact hx κ
  | succ a =>
    let Φ : ∀ l : K _⦋a + 1⦌, (hom (k := k) ((c.simplex l).obj 0) V).X ((a + 1 : ℕ) : ℤ) :=
      fun l => comp (k := k) 0 ((a + 1 : ℕ) : ℤ) ((a + 1 : ℕ) : ℤ) (zero_add _) ψ (c.leg l)
    obtain ⟨Θ, hΘdeg, hΘ, hΦΘ⟩ := hcol a Φ
      (fun l hl => by
        show comp (k := k) 0 ((a + 1 : ℕ) : ℤ) ((a + 1 : ℕ) : ℤ) (zero_add _) ψ (c.leg l) = 0
        rw [leg_eq_zero l hl, map_zero])
      (fun l => (d_comp_leg hψ l (a : ℤ) (by omega)).trans
        (h.comp_d_leg_eq_zero l a a (by omega) (zero_add _)))
      (fun κ => ⟨_, (d_comp_leg hψ κ ((a + 1 : ℕ) : ℤ) (by omega)).trans
        (h.comp_d_leg κ _ (zero_add _))⟩)
    choose x hx using hΦΘ
    let φ : ∀ (b : ℕ) (l : K _⦋b⦌) (n : ℤ), 1 + (b : ℤ) = n →
        (hom (k := k) ((c.simplex l).obj 0) V).X n := fun b l n hn =>
      if hb : b = a then by
        subst hb
        exact (show ((b + 1 : ℕ) : ℤ) = n by omega) ▸ Θ l
      else if hb' : b = a + 1 then if hl : l ∈ K.nonDegenerate b then by
          subst hb'
          exact (show ((a + 1 + 1 : ℕ) : ℤ) = n by omega) ▸ x l hl
        else 0
      else 0
    obtain ⟨η, hη⟩ := hc.exists_comp_one_eq hV φ fun b l n hn hl => by
      simp only [φ]
      split_ifs with hb hb' hl'
      · subst hb
        obtain rfl : n = ((b + 1 : ℕ) : ℤ) := by omega
        exact hΘdeg l hl
      · exact absurd hl' ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).1 hl)
      · rfl
      · rfl
    have hlow : c.VanishesBelow η a := fun b l hb n hn => by
      rw [hη b l n hn]
      simp only [φ]
      rw [dif_neg hb.ne, dif_neg (by omega)]
    have ha : ∀ l : K _⦋a⦌, comp (k := k) 1 a ((a + 1 : ℕ) : ℤ) (by omega) η (c.leg l) = Θ l :=
      fun l => by rw [hη a l]; simp only [φ, dif_pos rfl]
    refine ⟨η, hlow.mono (by omega), fun b l hb n hn => ?_, fun κ hκ => ?_⟩
    · obtain rfl : n = (b : ℤ) := by omega
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hb) with hb | rfl
      · exact hlow.d b l hb _ _
      · rw [comp_d_eq l ((b + 1 : ℕ) : ℤ) ((b : ℤ) - 1) (by omega) (by omega), ha, hΘ, zero_add,
          hlow.comp_d_leg_eq_zero]
        · omega
    · rw [comp_d_eq κ ((a + 1 + 1 : ℕ) : ℤ) (a : ℤ) (by omega) (by omega), hη (a + 1) κ,
        hlow.comp_d_leg κ _ (by omega)]
      simp only [φ, dif_neg (Nat.succ_ne_self a), dif_pos hκ, dite_true, ha]
      rw [hx κ hκ, sub_add_cancel]

/-- **A cycle of degree zero out of a universal apex is a boundary** when its composites with the
legs of the vertices are and the columns above the vertices are exact. -/
theorem IsUniversal.exists_eq_d (hcol : ∀ a, IsExactColumn c V a)
    (h₀ : ∀ l : K _⦋0⦌, ∃ x, ((hom (k := k) ((c.simplex l).obj 0) V).d 1 0).hom x =
      comp (k := k) 0 0 0 rfl ψ (c.leg l)) :
    ∃ η : (hom (k := k) T V).X 1, ((hom (k := k) T V).d 1 0).hom η = ψ := by
  classical
  let d₁ := ((hom (k := k) T V).d 1 0).hom
  let Inv : ℕ → (hom (k := k) T V).X 1 → Prop := fun a S =>
    c.VanishesBelow (ψ - d₁ S) a ∧ (a = 0 → S = 0)
  have hstep : ∀ a S, Inv a S → ∃ S', Inv (a + 1) S' ∧ c.VanishesBelow (S' - S) (a - 1) :=
    fun a S hS => by
      have hcyc : ((hom (k := k) T V).d 0 (-1)).hom (ψ - d₁ S) = 0 := by
        rw [map_sub, hψ, zero_sub, neg_eq_zero]
        exact LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom ((hom (k := k) T V).d_comp_d 1 0 (-1))) S
      obtain ⟨η, hη, hη'⟩ := exists_step hc hV hcyc hcol hS.1 fun ha l => by
        obtain rfl := hS.2 ha
        simpa [d₁] using h₀ l
      exact ⟨S + η, ⟨by simpa only [d₁, map_add, sub_sub] using hη', fun e => by simp at e⟩,
        by simpa using hη⟩
  choose next hnext hclose using hstep
  let S : ∀ a, { S // Inv a S } := fun a => Nat.rec
    ⟨0, fun b _ hb => absurd hb (Nat.not_lt_zero b), fun _ => rfl⟩
    (fun a S => ⟨next a S.1 S.2, hnext a S.1 S.2⟩) a
  have hstable : ∀ b a, b + 2 ≤ a → c.VanishesBelow ((S a).1 - (S (b + 2)).1) (b + 1) := by
    intro b a hba
    induction a, hba using Nat.le_induction with
    | base => intro b' l _ n hn; simp
    | succ a ha ih =>
      intro b' l hb' n hn
      rw [show (S (a + 1)).1 - (S (b + 2)).1 =
          ((S (a + 1)).1 - (S a).1) + ((S a).1 - (S (b + 2)).1) by abel, map_add,
        LinearMap.add_apply, ih b' l hb' n hn, add_zero]
      exact hclose a _ (S a).2 b' l (by omega) n hn
  obtain ⟨η, hη⟩ := hc.exists_comp_one_eq hV
    (fun b l n hn => comp (k := k) 1 b n hn (S (b + 2)).1 (c.leg l))
    fun b l n hn hl => (congrArg _ (leg_eq_zero l hl)).trans (map_zero _)
  refine ⟨η, sub_eq_zero.1 (hc.eq_zero hV 0 _ fun b l n hn => ?_)⟩
  have hη' : c.VanishesBelow (η - (S (b + 2)).1) (b + 1) := fun b' l' hb' n' hn' => by
    have e := hstable b' (b + 2) (by omega) b' l' (Nat.lt_succ_self b') n' hn'
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at e
    rw [map_sub, LinearMap.sub_apply, hη b' l' n' hn', e, sub_self]
  have h1 := hη'.d b l (Nat.lt_succ_self b) n hn
  have h2 := (S (b + 2)).2.1 b l (by omega) n hn
  rw [show d₁ η - ψ = d₁ (η - (S (b + 2)).1) - (ψ - d₁ (S (b + 2)).1) by rw [map_sub]; abel,
    map_sub, LinearMap.sub_apply, h1, h2, sub_zero]

end TopCocone

end InfinityCat.DGNerve

end
