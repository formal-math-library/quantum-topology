import Canon.InfinityCat.DifferentialGradedNerve
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.FirstVertex
import Canon.Lemmas.InfinityCat.UnderVertex.Basic
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ChainFamilies

/-!
# Arrows out of an object over a string of cycles, as families of chains

In a differential graded category over `ℤ` let `F` be a string of composable cycles of degree
zero.  Families of chains in the complexes of morphisms from `a` to the objects of `F`, carried
into each other by composition with `F`, are the values on the chains from the first vertex of a
simplex of the differential graded nerve, whose face opposite the first vertex is that of `F`.

## Main definitions and results

* `LanglandsSpectral.homFunctor a`: the complexes of morphisms out of `a`.
* `LanglandsSpectral.arrowSimplex`: the simplex of compatible families.
* `LanglandsSpectral.arrowSimplex.ext_of_last`: it depends on the values of the families on the
  faces that end at their places.
* `LanglandsSpectral.arrowSimplex.map_cons`: it is natural in the string.
* `LanglandsSpectral.arrowSimplex.exists_of_const`: over a constant string every simplex is one.
-/

noncomputable section

universe u v

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.DGNerve
  InfinityCat.DGNerve.Simplex EnrichedDGCategory

namespace LanglandsSpectral

variable {C : Type v} [EnrichedDGCategory.{u} ℤ C]

/-- Composition with a cycle of degree zero, on the complexes of morphisms out of `a`. -/
def postCycle (a : C) {X Y : ZeroCycles ℤ C} (f : X ⟶ Y) :
    hom (k := ℤ) a X.as ⟶ hom (k := ℤ) a Y.as where
  f m := ModuleCat.ofHom (comp (k := ℤ) 0 m m (zero_add m) f.1)
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine (leibniz (k := ℤ) 0 i i (-1) j j (zero_add i) (by norm_num) hij' hij' f.1 x).trans ?_
    rw [LinearMap.mem_ker.1 f.2, map_zero, LinearMap.zero_apply, zero_add, Int.negOnePow_zero,
      one_smul]
    rfl

/-- The values of composition with a cycle. -/
theorem postCycle_f (a : C) {X Y : ZeroCycles ℤ C} (f : X ⟶ Y) (m : ℤ)
    (x : (hom (k := ℤ) a X.as).X m) :
    ((postCycle a f).f m).hom x = comp (k := ℤ) 0 m m (zero_add m) f.1 x :=
  rfl

/-- The complexes of morphisms out of an object, as a functor on the cycles of degree zero. -/
def homFunctor (a : C) : ZeroCycles ℤ C ⥤ ChainComplex (ModuleCat.{u} ℤ) ℤ where
  obj X := hom (k := ℤ) a X.as
  map f := postCycle a f
  map_id _ := HomologicalComplex.hom_ext _ _ fun m =>
    ModuleCat.hom_ext (LinearMap.ext fun x => EnrichedDGCategory.id_comp (k := ℤ) m x)
  map_comp f g := HomologicalComplex.hom_ext _ _ fun m =>
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      EnrichedDGCategory.assoc (k := ℤ) 0 0 m 0 m m rfl (zero_add m) (zero_add m) (zero_add m)
        g.1 f.1 x)

section

variable {a : C} {n : ℕ}

/-- The vertices of a chain from the first vertex, after that one. -/
def chainFace {m : ℕ} {j : Fin (n + 1)} {c : Fin m → Fin (n + 2)}
    (h : IsStrictChain 0 j.succ c) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.lastCases j (dropFirst ∘ c), fun x y hxy => by
    have hc : ∀ t, (dropFirst (c t)).succ = c t := fun t => by
      obtain ⟨e, he⟩ := (c t).eq_succ_of_ne_zero (h.left_lt t).ne'
      rw [he, dropFirst_succ]
    induction y using Fin.lastCases with
    | last =>
      induction x using Fin.lastCases with
      | last => exact le_rfl
      | cast x =>
        refine Fin.succ_le_succ_iff.1 ?_
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Function.comp_apply, hc]
        exact (h.lt_right x).le
    | cast y =>
      induction x using Fin.lastCases with
      | last => exact absurd hxy (not_le.2 (Fin.castSucc_lt_last y))
      | cast x =>
        refine Fin.succ_le_succ_iff.1 ?_
        simp only [Fin.lastCases_castSucc, Function.comp_apply, hc]
        exact h.strictMono.monotone (Fin.castSucc_le_castSucc_iff.1 hxy)⟩

/-- The last vertex of the face of a chain. -/
@[simp]
theorem chainFace_last {m : ℕ} {j : Fin (n + 1)} {c : Fin m → Fin (n + 2)}
    (h : IsStrictChain 0 j.succ c) : (chainFace h).toOrderHom (Fin.last m) = j :=
  Fin.lastCases_last (motive := fun _ => Fin (n + 1)) (last := j) (cast := dropFirst ∘ c)

/-- The other vertices of the face of a chain. -/
@[simp]
theorem chainFace_castSucc {m : ℕ} {j : Fin (n + 1)} {c : Fin m → Fin (n + 2)}
    (h : IsStrictChain 0 j.succ c) (t : Fin m) :
    ((chainFace h).toOrderHom t.castSucc).succ = c t := by
  change (Fin.lastCases (motive := fun _ => Fin (n + 1)) j (dropFirst ∘ c) t.castSucc).succ = c t
  rw [Fin.lastCases_castSucc, Function.comp_apply]
  obtain ⟨e, he⟩ := (c t).eq_succ_of_ne_zero (h.left_lt t).ne'
  rw [he, dropFirst_succ]

/-- A map of simplices is the face of the chain with its vertices. -/
theorem chainFace_eq {m : ℕ} {j : Fin (n + 1)} {c : Fin m → Fin (n + 2)}
    (h : IsStrictChain 0 j.succ c) (g : ⦋m⦌ ⟶ ⦋n⦌) (hl : g.toOrderHom (Fin.last m) = j)
    (hc : ∀ t : Fin m, (g.toOrderHom t.castSucc).succ = c t) : chainFace h = g := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => ?_))
  induction t using Fin.lastCases with
  | last => exact (chainFace_last h).trans hl.symm
  | cast t => exact Fin.succ_injective _ ((chainFace_castSucc h t).trans (hc t).symm)

variable (a) (F : ComposableArrows (ZeroCycles ℤ C) n)
  (φ : ∀ j, familySubgroup (hom (k := ℤ) a (F.obj j).as) ⦋n⦌)

/-- Compatibility of families along a string, on the faces that end at the place of the first. -/
def IsCompatible : Prop :=
  ∀ i j (h : i ≤ j) (m : ℕ) (g : ⦋m⦌ ⟶ ⦋n⦌), g.toOrderHom (Fin.last m) = i →
    ((postCycle a (F.map (homOfLE h))).f m).hom ((φ i).1 m g) = (φ j).1 m g

variable {a F φ} in
/-- Families carried into each other by the string are compatible. -/
theorem isCompatible_of_mapFamily_eq
    (h : ∀ i j (h : i ≤ j), mapFamily (postCycle a (F.map (homOfLE h))) ⦋n⦌ (φ i) = φ j) :
    IsCompatible a F φ :=
  fun i j hij m g _ => congrFun (congrFun (congrArg Subtype.val (h i j hij)) m) g

/-- The simplex of the string, in the differential graded nerve. -/
abbrev stringSimplex : Simplex ℤ C n :=
  (nerveToDGNerve ℤ C).app (op ⦋n⦌) F

open Classical in
/-- The values of the families on the chains from the first vertex, and of the string elsewhere. -/
def arrowValues (m : ℕ) (i j : Fin (n + 2)) (c : Fin m → Fin (n + 2)) :
    (hom (k := ℤ) (consObj a (stringSimplex F) i) (consObj a (stringSimplex F) j)).X (m : ℤ) :=
  Fin.cases (motive := fun i => (hom (k := ℤ) (consObj a (stringSimplex F) i)
      (consObj a (stringSimplex F) j)).X (m : ℤ))
    (Fin.cases (motive := fun j => (hom (k := ℤ) a (consObj a (stringSimplex F) j)).X (m : ℤ))
      (consValue a (stringSimplex F) m 0 0 c)
      (fun j => if h : IsStrictChain 0 j.succ c then (φ j).1 m (chainFace h) else 0) j)
    (fun i => consValue a (stringSimplex F) m i.succ j c) i

variable {a F φ}

/-- Off the chains from the first vertex the values are those of the string. -/
theorem arrowValues_rest (m : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) (c : Fin m → Fin (n + 2)) :
    arrowValues a F φ m i.succ j c = consValue a (stringSimplex F) m i.succ j c :=
  rfl

/-- The values on the strict chains from the first vertex are those of the families. -/
theorem arrowValues_strict {m : ℕ} {j : Fin (n + 1)} {c : Fin m → Fin (n + 2)}
    (h : IsStrictChain 0 j.succ c) :
    arrowValues a F φ m 0 j.succ c = (φ j).1 m (chainFace h) :=
  dif_pos h

/-- Above degree zero the values of a string vanish. -/
theorem arrowValues_rest_eq_zero {p : ℕ} (hp : 1 ≤ p) {v : Fin (n + 2)} (hv : v ≠ 0)
    {j : Fin (n + 1)} {d : Fin p → Fin (n + 2)} (hd : IsChain v j.succ d) :
    arrowValues a F φ p v j.succ d = 0 := by
  obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨v, rfl⟩ := v.eq_succ_of_ne_zero hv
  exact (rawValue_eq (stringSimplex F) (isChain_dropFirst hd)).trans rfl

/-- A family followed by the string is the family at the end. -/
theorem comp_arrowValues (hφ : IsCompatible a F φ) {p q m : ℕ} (hp : p = 0) (hq : q = m)
    (h : (p : ℤ) + (q : ℤ) = (m : ℤ)) {w : Fin (n + 2)} {v j : Fin (n + 1)} (hw : w = v.succ)
    {d : Fin p → Fin (n + 2)} (hd : IsChain w j.succ d) {e : Fin q → Fin (n + 2)}
    (he : IsStrictChain 0 w e) (g : ⦋m⦌ ⟶ ⦋n⦌) (hl : g.toOrderHom (Fin.last m) = v)
    (hc : ∀ t : Fin m, (g.toOrderHom t.castSucc).succ = e (Fin.cast hq.symm t)) :
    comp (k := ℤ) (p : ℤ) (q : ℤ) (m : ℤ) h (arrowValues a F φ p w j.succ d)
      (arrowValues a F φ q 0 w e) = (φ j).1 m g := by
  subst hp hq hw
  have hvj : v ≤ j := Fin.succ_le_succ_iff.1 hd.le
  rw [← hφ v j hvj _ g hl, postCycle_f, arrowValues_strict he, chainFace_eq he g hl hc]
  refine congrArg (fun f => comp (k := ℤ) _ _ _ _ f _) ?_
  exact (rawValue_eq (stringSimplex F) (isChain_dropFirst hd)).trans rfl

variable (a F φ) in
/-- **The simplex of compatible families over a string.** -/
def arrowSimplex (hφ : IsCompatible a F φ) : Simplex ℤ C (n + 1) where
  obj := consObj a (stringSimplex F)
  f m i j c _ := arrowValues a F φ m i j c
  f_self i c h := by
    induction i using Fin.cases with
    | zero => exact (consZero a (stringSimplex F)).f_self 0 c h
    | succ i => exact (consZero a (stringSimplex F)).f_self i.succ c h
  f_eq_zero m i j c h hn := by
    induction i using Fin.cases with
    | succ i => exact (consZero a (stringSimplex F)).f_eq_zero m i.succ j c h hn
    | zero =>
      induction j using Fin.cases with
      | zero => exact (consZero a (stringSimplex F)).f_eq_zero m 0 0 c h hn
      | succ j => exact dif_neg hn
  d_f_zero i j c h hs := by
    induction i using Fin.cases with
    | succ i => exact (consZero a (stringSimplex F)).d_f_zero i.succ j c h hs
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd hs.lt (lt_irrefl _)
      | succ j =>
        rw [arrowValues_strict hs]
        exact (φ j).2.2.1 _
  d_f_succ m i j c h hs := by
    induction j using Fin.cases with
    | zero => exact absurd hs.lt (not_lt_of_ge (Fin.zero_le i))
    | succ j =>
      induction i using Fin.cases with
      | succ i =>
        refine ((consZero a (stringSimplex F)).d_f_succ m i.succ j.succ c h hs).trans
          (Finset.sum_congr rfl fun t _ => ?_)
        obtain ⟨e, he⟩ := (c t).eq_succ_of_ne_zero
          ((Fin.zero_le i.succ).trans_lt (hs.left_lt t)).ne'
        have key : ∀ (v : Fin (n + 2)) (p : ℕ) (d : Fin p → Fin (n + 2)) (w : Fin (n + 2)),
            v ≠ 0 → consValue a (stringSimplex F) p v w d = arrowValues a F φ p v w d := by
          intro v p d w hv
          obtain ⟨v, rfl⟩ := v.eq_succ_of_ne_zero hv
          rfl
        congr 3
        exact congrArg (fun x => comp (k := ℤ) _ _ _ _ x)
          (key (c t) _ _ _ (by rw [he]; exact Fin.succ_ne_zero e))
      | zero =>
        have hdel : ∀ t : Fin (m + 1), IsStrictChain 0 j.succ (c ∘ t.succAbove) := fun t =>
          ⟨hs.lt, hs.strictMono.comp (Fin.strictMono_succAbove t), fun s => hs.left_lt _,
            fun s => hs.lt_right _⟩
        rw [arrowValues_strict hs]
        refine ((φ j).2.2.2 m (chainFace hs)).trans ?_
        rw [facesSum, Fin.sum_univ_castSucc]
        have hface : ∀ t : Fin (m + 1), SimplexCategory.δ t.castSucc ≫ chainFace hs =
            chainFace (hdel t) := fun t => by
          refine (chainFace_eq (hdel t) _ ?_ fun s => ?_).symm
          · change (chainFace hs).toOrderHom (t.castSucc.succAbove (Fin.last m)) = j
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last t)),
              Fin.succ_last, chainFace_last]
          · change ((chainFace hs).toOrderHom (t.castSucc.succAbove s.castSucc)).succ = _
            rw [Fin.castSucc_succAbove_castSucc, chainFace_castSucc]
            rfl
        refine Eq.trans ?_ ((Finset.sum_congr rfl fun t _ =>
          (Units.smul_def _ _).trans (zsmul_sub _ _ _)).trans
          ((Finset.sum_sub_distrib _ _).trans (sub_eq_add_neg _ _))).symm
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => ?_) ?_
        · rw [hface, arrowValues_strict (hdel t)]
          rfl
        · rw [Finset.sum_eq_single (Fin.last m)]
          · rw [show ((m + 1 - (Fin.last m : ℕ) : ℕ) : ℤ).negOnePow = -1 by
                simp [Int.negOnePow_one],
              show faceSign m ((Fin.last (m + 1)) : ℕ) = 1 by simp [faceSign], one_zsmul]
            refine Eq.trans ?_ ((congrArg (- ·) (neg_one_zsmul _)).trans (neg_neg _)).symm
            obtain ⟨v, hv⟩ := (c (Fin.last m)).eq_succ_of_ne_zero (hs.left_lt _).ne'
            refine (comp_arrowValues hφ (e := lowerPart c (Fin.last m)) (Nat.sub_self m) rfl
              (by simp) hv
              (h.upper _) ⟨hs.left_lt _, fun x y hxy => hs.strictMono hxy, fun x => hs.left_lt _,
                fun (x : Fin ((Fin.last m : Fin (m + 1)) : ℕ)) =>
                  hs.strictMono (Fin.lt_def.2 x.isLt)⟩ _ ?_ fun t => ?_).symm
            · refine Fin.succ_injective _ (Eq.trans ?_ hv)
              change ((chainFace hs).toOrderHom
                ((Fin.last (m + 1)).succAbove (Fin.last m))).succ = _
              rw [Fin.succAbove_last, chainFace_castSucc]
            · change ((chainFace hs).toOrderHom
                ((Fin.last (m + 1)).succAbove t.castSucc)).succ = _
              rw [Fin.succAbove_last, chainFace_castSucc]
              rfl
          · intro t _ ht
            refine (congrArg _ ?_).trans (zsmul_zero _)
            have hne : (t : ℕ) ≠ m := fun e => ht (Fin.ext (by simpa using e))
            rw [arrowValues_rest_eq_zero (by omega) (hs.left_lt t).ne' (h.upper t)]
            exact LinearMap.congr_fun (map_zero _) _
          · exact fun h => absurd (Finset.mem_univ _) h

/-- The first vertex. -/
@[simp]
theorem arrowSimplex_obj (hφ : IsCompatible a F φ) :
    (arrowSimplex a F φ hφ).obj = consObj a (stringSimplex F) :=
  (rfl)

/-- The values on the strict chains from the first vertex. -/
theorem arrowSimplex_f (hφ : IsCompatible a F φ) {m : ℕ} {j : Fin (n + 1)}
    {c : Fin m → Fin (n + 2)} (h : IsChain 0 j.succ c) (hs : IsStrictChain 0 j.succ c) :
    (arrowSimplex a F φ hφ).f m 0 j.succ c h = (φ j).1 m (chainFace hs) :=
  dif_pos hs

namespace arrowSimplex

/-- Only the values of the families on the faces that end at their places matter. -/
theorem ext_of_last {φ' : ∀ j, familySubgroup (hom (k := ℤ) a (F.obj j).as) ⦋n⦌}
    (hφ : IsCompatible a F φ) (hφ' : IsCompatible a F φ')
    (h : ∀ (m : ℕ) (g : ⦋m⦌ ⟶ ⦋n⦌), (φ (g.toOrderHom (Fin.last m))).1 m g =
      (φ' (g.toOrderHom (Fin.last m))).1 m g) :
    arrowSimplex a F φ hφ = arrowSimplex a F φ' hφ' := by
  refine ext_of_forall rfl fun m i j c hc => heq_of_eq ?_
  induction i using Fin.cases with
  | succ i => rfl
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j =>
      by_cases hs : IsStrictChain 0 j.succ c
      · refine (arrowSimplex_f hφ hc hs).trans (Eq.trans ?_ (arrowSimplex_f hφ' hc hs).symm)
        have := h m (chainFace hs)
        rwa [chainFace_last] at this
      · refine (dif_neg hs).trans (Eq.symm ?_)
        exact dif_neg hs

/-- The string restricted along a map of simplices. -/
abbrev restrictString {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (F : ComposableArrows (ZeroCycles ℤ C) n) :
    ComposableArrows (ZeroCycles ℤ C) n' :=
  (nerve (ZeroCycles ℤ C)).map θ.op F

/-- Compatible families restrict to compatible families. -/
theorem isCompatible_restrict (hφ : IsCompatible a F φ) {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) :
    IsCompatible a (restrictString θ F) fun j => restrictFamily θ (φ (θ.toOrderHom j)) :=
  fun _ _ hij _ g hg => hφ _ _ (θ.toOrderHom.monotone hij) _ (g ≫ θ) (congrArg θ.toOrderHom hg)

/-- **The simplex of families is natural in the string.** -/
theorem map_cons (hφ : IsCompatible a F φ) {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) :
    (arrowSimplex a F φ hφ).map (underVertex.cons θ).toOrderHom =
      arrowSimplex a (restrictString θ F) _ (isCompatible_restrict hφ θ) := by
  let F' := restrictString θ F
  have hτ : (stringSimplex F).map θ.toOrderHom = stringSimplex F' :=
    (NatTrans.naturality_apply (nerveToDGNerve ℤ C) θ.op F).symm
  have hz : (consZero a (stringSimplex F)).map (underVertex.cons θ).toOrderHom =
      consZero a (stringSimplex F') :=
    (map_consZero a (stringSimplex F) θ.toOrderHom _ rfl fun _ => rfl).trans
      (congrArg (consZero a) hτ)
  have hobj : ((arrowSimplex a F φ hφ).map (underVertex.cons θ).toOrderHom).obj =
      consObj a (stringSimplex F') := congrArg Simplex.obj hz
  refine ext_of_forall hobj fun m i j c h => ?_
  induction i using Fin.cases with
  | succ i => exact f_heq hz rfl rfl rfl h h
  | zero =>
    induction j using Fin.cases with
    | zero => exact f_heq hz rfl rfl rfl h h
    | succ j =>
      let β := (underVertex.cons θ).toOrderHom
      refine heq_of_eq ?_
      change arrowValues a F φ m 0 (θ.toOrderHom j).succ (β ∘ c) =
        arrowValues a F' (fun j => restrictFamily θ (φ (θ.toOrderHom j))) m 0 j.succ c
      by_cases hs : IsStrictChain 0 j.succ c
      swap
      · refine (dif_neg fun hs' => hs (h.isStrictChain_of_map β hs')).trans (Eq.symm ?_)
        exact dif_neg hs
      rw [arrowValues_strict hs]
      change _ = (φ (θ.toOrderHom j)).1 m (chainFace hs ≫ θ)
      have hval : ∀ t, ((chainFace hs ≫ θ).toOrderHom t.castSucc).succ = (β ∘ c) t := fun t => by
        rw [Function.comp_apply, ← chainFace_castSucc hs t]
        rfl
      have hlast : (chainFace hs ≫ θ).toOrderHom (Fin.last m) = θ.toOrderHom j :=
        congrArg θ.toOrderHom (chainFace_last hs)
      by_cases hs' : IsStrictChain 0 (θ.toOrderHom j).succ (β ∘ c)
      · rw [arrowValues_strict hs', chainFace_eq hs' _ hlast hval]
      · refine (dif_neg hs').trans ((φ _).2.1 m _ fun hinj => hs' ?_).symm
        have hmono : StrictMono (chainFace hs ≫ θ).toOrderHom :=
          (chainFace hs ≫ θ).toOrderHom.monotone.strictMono_of_injective hinj
        refine ⟨Fin.succ_pos _, fun s t hst => ?_, fun t => ?_, fun t => ?_⟩
        · rw [← hval, ← hval]
          exact Fin.succ_lt_succ_iff.2 (hmono (Fin.castSucc_lt_castSucc_iff.2 hst))
        · rw [← hval]
          exact Fin.succ_pos _
        · rw [← hval, ← hlast]
          exact Fin.succ_lt_succ_iff.2 (hmono (Fin.castSucc_lt_last t))

/-- The face opposite the first vertex is the string. -/
theorem map_tailFace (hφ : IsCompatible a F φ) :
    (arrowSimplex a F φ hφ).map (underVertex.tailFace ⦋n⦌).toOrderHom = stringSimplex F := by
  refine ext_of_forall rfl fun m i j c h => heq_of_eq ?_
  show (stringSimplex F).rawValue m i j (dropFirst ∘ Fin.succ ∘ c) = _
  rw [show dropFirst ∘ Fin.succ ∘ c = c from funext fun t => dropFirst_succ (c t)]
  exact rawValue_eq _ h

/-- Families on equal strings give equal simplices. -/
theorem congr {F' : ComposableArrows (ZeroCycles ℤ C) n} (hF : F = F')
    {φ' : ∀ j, familySubgroup (hom (k := ℤ) a (F'.obj j).as) ⦋n⦌} (h : HEq φ φ')
    (hφ : IsCompatible a F φ) (hφ' : IsCompatible a F' φ') :
    arrowSimplex a F φ hφ = arrowSimplex a F' φ' hφ' := by
  subst hF
  obtain rfl := eq_of_heq h
  rfl

variable (a n) in
/-- The constant string at an object. -/
abbrev constString (X : ZeroCycles ℤ C) : ComposableArrows (ZeroCycles ℤ C) n :=
  (Functor.const _).obj X

/-- A single family is compatible along the constant string. -/
theorem isCompatible_const {X : ZeroCycles ℤ C} (ψ : familySubgroup (hom (k := ℤ) a X.as) ⦋n⦌) :
    IsCompatible a (constString n X) fun _ => ψ :=
  fun _ _ _ m _ _ => EnrichedDGCategory.id_comp (k := ℤ) (m : ℤ) _

/-- Simplices over constant strings are equal only for equal families. -/
theorem const_injective {X : ZeroCycles ℤ C} {ψ ψ' : familySubgroup (hom (k := ℤ) a X.as) ⦋n⦌}
    (h : arrowSimplex a (constString n X) _ (isCompatible_const ψ) =
      arrowSimplex a (constString n X) _ (isCompatible_const ψ')) : ψ = ψ' := by
  refine Subtype.ext (funext fun m => funext fun g => ?_)
  by_cases hg : Function.Injective g.toOrderHom
  swap
  · rw [ψ.2.1 m g hg, ψ'.2.1 m g hg]
  have hm : StrictMono g.toOrderHom := g.toOrderHom.monotone.strictMono_of_injective hg
  let c : Fin m → Fin (n + 2) := fun t => (g.toOrderHom t.castSucc).succ
  have hs : IsStrictChain 0 (g.toOrderHom (Fin.last m)).succ c :=
    ⟨Fin.succ_pos _, fun s t hst => Fin.succ_lt_succ_iff.2
      (hm (Fin.castSucc_lt_castSucc_iff.2 hst)), fun t => Fin.succ_pos _,
      fun t => Fin.succ_lt_succ_iff.2 (hm (Fin.castSucc_lt_last t))⟩
  have e := eq_of_heq (f_heq h (m := m) rfl rfl rfl hs.isChain hs.isChain)
  have e' := (arrowSimplex_f _ _ hs).symm.trans (e.trans (arrowSimplex_f _ _ hs))
  rw [chainFace_eq hs g rfl fun t => rfl] at e'
  exact e'

/-- **Over a constant string every simplex is given by a family.** -/
theorem exists_of_const {X : ZeroCycles ℤ C} (x : Simplex ℤ C (n + 1)) (h₀ : x.obj 0 = a)
    (htail : x.map (underVertex.tailFace ⦋n⦌).toOrderHom = stringSimplex (constString n X)) :
    ∃ ψ : familySubgroup (hom (k := ℤ) a X.as) ⦋n⦌,
      arrowSimplex a (constString n X) _ (isCompatible_const ψ) = x := by
  let τ := stringSimplex (constString n X)
  have hobj : x.obj = consObj a τ := funext <| Fin.cases h₀ fun i =>
    congrFun (congrArg Simplex.obj htail) i
  obtain ⟨y, hy⟩ : ∃ y : Simplex ℤ C (n + 1), y = x := ⟨x, rfl⟩
  subst hy
  rw [← castObj_eq y (consObj a τ) hobj] at htail ⊢
  generalize hz : y.castObj (consObj a τ) hobj = z at htail ⊢
  obtain ⟨o, f, h₁, h₂, h₃, h₄⟩ := z
  obtain rfl : o = consObj a τ := (congrArg Simplex.obj hz).symm
  have rest : ∀ (p : ℕ) (v : Fin (n + 1)) (w : Fin (n + 2)) (d : Fin p → Fin (n + 2))
      (h : IsChain v.succ w d), f p v.succ w d h = consValue a τ p v.succ w d := by
    intro p v w d h
    obtain ⟨w, rfl⟩ := w.eq_succ_of_ne_zero ((Fin.succ_pos v).trans_le h.le).ne'
    obtain ⟨d, rfl⟩ : ∃ d' : Fin p → Fin (n + 1), d = Fin.succ ∘ d' :=
      ⟨dropFirst ∘ d, funext fun t => (succ_dropFirst h t).symm⟩
    have h' : IsChain v w d := ⟨Fin.succ_le_succ_iff.1 h.le,
      fun s t hst => Fin.succ_le_succ_iff.1 (h.mono hst),
      fun t => Fin.succ_le_succ_iff.1 (h.left_le t),
      fun t => Fin.succ_le_succ_iff.1 (h.le_right t)⟩
    refine (eq_of_heq (f_heq htail (m := p) rfl rfl rfl h' h')).trans ?_
    refine ((rawValue_eq τ h').symm.trans ?_)
    exact congrArg (τ.rawValue p v w) (funext fun t => (dropFirst_succ (d t)).symm)
  let ch : ∀ m, (⦋m⦌ ⟶ ⦋n⦌) → Fin m → Fin (n + 2) := fun m g t =>
    (g.toOrderHom t.castSucc).succ
  have hch : ∀ m g, IsChain 0 (g.toOrderHom (Fin.last m)).succ (ch m g) := fun m g =>
    ⟨Fin.zero_le _, fun s t hst => Fin.succ_le_succ_iff.2
      (g.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.2 hst)), fun t => Fin.zero_le _,
      fun t => Fin.succ_le_succ_iff.2 (g.toOrderHom.monotone (Fin.le_last _))⟩
  have hdeg : ∀ m (g : ⦋m⦌ ⟶ ⦋n⦌), ¬ Function.Injective g.toOrderHom →
      f m 0 (g.toOrderHom (Fin.last m)).succ (ch m g) (hch m g) = 0 := by
    intro m g hg
    cases m with
    | zero => exact absurd (fun a b _ => Subsingleton.elim (α := Fin 1) a b) hg
    | succ m =>
      refine h₂ m _ _ _ _ fun hs => hg (StrictMono.injective fun s t hst => ?_)
      induction t using Fin.lastCases with
      | last =>
        obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 hst.ne
        exact Fin.succ_lt_succ_iff.1 (hs.lt_right s)
      | cast t =>
        obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 (hst.trans (Fin.castSucc_lt_last t)).ne
        exact Fin.succ_lt_succ_iff.1 (hs.strictMono (Fin.castSucc_lt_castSucc_iff.1 hst))
  have hcomp : ∀ (q m : ℕ) (hqm : q = m) (p : ℕ) (hp : p = 0) (h : (p : ℤ) + (q : ℤ) = (m : ℤ))
      (v : Fin (n + 1)) (j : Fin (n + 1)) (d : Fin p → Fin (n + 2))
      (hd : IsChain v.succ j.succ d) (u : (hom (k := ℤ) a X.as).X (q : ℤ)),
      comp (k := ℤ) (p : ℤ) (q : ℤ) (m : ℤ) h (f p v.succ j.succ d hd) u = hqm ▸ u := by
    intro q m hqm p hp h v j d hd u
    subst hqm hp
    rw [rest]
    refine (congrArg (fun e => comp (k := ℤ) _ _ _ _ e u) ?_).trans
      (EnrichedDGCategory.id_comp (k := ℤ) (q : ℤ) u)
    exact (rawValue_eq τ (isChain_dropFirst hd)).trans rfl
  refine ⟨⟨fun m g => f m 0 (g.toOrderHom (Fin.last m)).succ (ch m g) (hch m g), hdeg,
    fun g => h₃ _ _ _ _ ⟨Fin.succ_pos _, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩,
    fun m g => ?_⟩, ?_⟩
  · by_cases hg : Function.Injective g.toOrderHom
    swap
    · exact (congrArg _ (hdeg (m + 1) g hg)).trans ((map_zero _).trans
        (chainFamilies.facesSum_eq_zero_of_not_injective
          (C := hom (k := ℤ) a X.as) _ hdeg g hg).symm)
    have hm : StrictMono g.toOrderHom := g.toOrderHom.monotone.strictMono_of_injective hg
    have hs : IsStrictChain 0 (g.toOrderHom (Fin.last (m + 1))).succ (ch (m + 1) g) :=
      ⟨Fin.succ_pos _, fun s t hst => Fin.succ_lt_succ_iff.2
        (hm (Fin.castSucc_lt_castSucc_iff.2 hst)), fun t => Fin.succ_pos _,
        fun t => Fin.succ_lt_succ_iff.2 (hm (Fin.castSucc_lt_last t))⟩
    have key : ∀ (q : ℕ) (hqm : q = m) (j' j : Fin (n + 1)) (hj : j' = j)
        (e' : Fin q → Fin (n + 2)) (e : Fin m → Fin (n + 2)) (_ : ∀ t, e' t = e (Fin.cast hqm t))
        (h' : IsChain 0 j'.succ e') (h : IsChain 0 j.succ e),
        (hqm ▸ f q 0 j'.succ e' h' : (hom (k := ℤ) a X.as).X (m : ℤ)) = f m 0 j.succ e h := by
      rintro q rfl j' _ rfl e' e he h' h
      obtain rfl : e' = e := funext he
      rfl
    refine (h₄ m _ _ _ (hch (m + 1) g) hs).trans ?_
    refine ((Finset.sum_congr rfl fun t _ => (Units.smul_def _ _).trans (zsmul_sub _ _ _)).trans
      ((Finset.sum_sub_distrib _ _).trans (sub_eq_add_neg _ _))).trans ?_
    refine Eq.trans ?_ (Fin.sum_univ_castSucc _).symm
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => ?_) ?_
    · refine congrArg (fun z => faceSign m t • z) (key m rfl _ _ ?_ _ _ (fun s => ?_) _ _).symm
        |>.symm
      · change _ = g.toOrderHom (t.castSucc.succAbove (Fin.last m))
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last t)),
          Fin.succ_last]
      · change _ = (g.toOrderHom (t.castSucc.succAbove s.castSucc)).succ
        rw [Fin.castSucc_succAbove_castSucc]
        rfl
    · rw [Finset.sum_eq_single (Fin.last m)]
      · rw [show ((m + 1 - (Fin.last m : ℕ) : ℕ) : ℤ).negOnePow = -1 by simp [Int.negOnePow_one],
          show faceSign m ((Fin.last (m + 1)) : ℕ) = 1 by simp [faceSign]]
        refine Eq.trans ?_ (one_zsmul _).symm
        refine ((congrArg (- ·) (neg_one_zsmul _)).trans (neg_neg _)).trans ?_
        obtain ⟨v, hv⟩ := (ch (m + 1) g (Fin.last m)).eq_succ_of_ne_zero (hs.left_lt _).ne'
        have hcomp' : ∀ (w : Fin (n + 2)) (_ : w = v.succ) (q : ℕ) (hqm : q = m) (p : ℕ) (_ : p = 0)
            (h : (p : ℤ) + (q : ℤ) = (m : ℤ)) (j : Fin (n + 1)) (d : Fin p → Fin (n + 2))
            (hd : IsChain w j.succ d) (e : Fin q → Fin (n + 2)) (he : IsChain 0 w e)
            (e' : Fin m → Fin (n + 2)) (he' : IsChain 0 v.succ e')
            (_ : ∀ t, e t = e' (Fin.cast hqm t)),
            comp (k := ℤ) (p : ℤ) (q : ℤ) (m : ℤ) h (f p w j.succ d hd) (f q 0 w e he) =
              f m 0 v.succ e' he' := by
          rintro w rfl q rfl p hp h j d hd e he e' he' hee
          obtain rfl : e = e' := funext hee
          exact hcomp q q rfl p hp h v j d hd _
        have hlast : g.toOrderHom ((Fin.last (m + 1)).succAbove (Fin.last m)) = v := by
          refine Fin.succ_injective _ (Eq.trans ?_ hv)
          rw [Fin.succAbove_last]
        refine (hcomp' _ hv m rfl _ (Nat.sub_self m) (by simp)
          (g.toOrderHom (Fin.last (m + 1))) _ _ (lowerPart (ch (m + 1) g) (Fin.last m)) _
          (fun s => (g.toOrderHom s.castSucc.castSucc).succ)
          ⟨Fin.zero_le _, fun x y hxy => Fin.succ_le_succ_iff.2 (g.toOrderHom.monotone
            (Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_le_castSucc_iff.2 hxy))),
            fun x => Fin.zero_le _, fun x => hv ▸ Fin.succ_le_succ_iff.2 (g.toOrderHom.monotone
            (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _)))⟩ fun s => rfl).trans
          (key m rfl _ _ hlast.symm _ _ (fun s => ?_) _ _)
        · change _ = (g.toOrderHom ((Fin.last (m + 1)).succAbove s.castSucc)).succ
          rw [Fin.succAbove_last]
      · intro t _ ht
        refine (congrArg _ ?_).trans (zsmul_zero _)
        have hne : (t : ℕ) ≠ m := fun e => ht (Fin.ext (by simpa using e))
        obtain ⟨v, hv⟩ := (ch (m + 1) g t).eq_succ_of_ne_zero (hs.left_lt t).ne'
        have hup : ∀ (w : Fin (n + 2)) (_ : w = v.succ) (p : ℕ) (_ : 1 ≤ p) (j : Fin (n + 1))
            (d : Fin p → Fin (n + 2)) (hd : IsChain w j.succ d), f p w j.succ d hd = 0 := by
          rintro w rfl (_ | p) hp j d hd
          · omega
          · exact (rest _ v _ d hd).trans
              ((rawValue_eq τ (isChain_dropFirst hd)).trans rfl)
        rw [hup _ hv _ (by omega)]
        exact LinearMap.congr_fun (map_zero _) _
      · exact fun h => absurd (Finset.mem_univ _) h
  · refine ext_of_forall rfl fun m i j c h => heq_of_eq ?_
    induction i using Fin.cases with
    | succ i => exact (rest m i j c h).symm
    | zero =>
      induction j using Fin.cases with
      | zero =>
        cases m with
        | zero => exact (h₁ 0 c h).symm
        | succ m => exact (h₂ m 0 0 c h fun hs => hs.lt.ne rfl).symm
      | succ j =>
        by_cases hs : IsStrictChain 0 j.succ c
        · refine (arrowSimplex_f _ h hs).trans ?_
          have key : ∀ (j' : Fin (n + 1)) (hj : j' = j) (c' : Fin m → Fin (n + 2)) (_ : c' = c)
              (h' : IsChain 0 j'.succ c'), f m 0 j'.succ c' h' = f m 0 j.succ c h := by
            rintro _ rfl _ rfl h'
            rfl
          exact key _ (chainFace_last hs) _ (funext fun t => chainFace_castSucc hs t) _
        · cases m with
          | zero => exact absurd (show IsStrictChain 0 j.succ c from
              ⟨Fin.succ_pos _, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩) hs
          | succ m =>
            exact (Simplex.f_eq_zero _ m 0 j.succ c h hs).trans (h₂ m 0 j.succ c h hs).symm

end arrowSimplex

end

end LanglandsSpectral

end
