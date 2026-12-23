import Canon.Lemmas.LatticeConjectures.WalkerWang.General.RawChain
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.TimeJunctions
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.TowerFrames

/-!
# The junctions of a curve at a dart as a vector

Given the junction with which each visit of a curve enters and the one with which it leaves, the
junctions of a visit at a dart make a vector into its exit and entry beside any label, and those
of all visits, in the order of time, a vector into the word of the dart. The vectors of a visit
at a dart are a frame of its strings, and stacked they are the vector of the word.

## Main definitions

* `LatticeConjectures.Modular.visitVec`, `LatticeConjectures.Modular.visitAmplitude`.

## Main results

* `LatticeConjectures.Modular.sum_adjointHom_visitVec_comp`: the frame.
* `LatticeConjectures.Modular.exists_stackVec_pairVec_eq`: stacked pairs are the vector of the
  stacked word.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB LatticeConjectures.Modular

universe u w

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- Equal labels in front change nothing. -/
theorem adjointHom_eqToHom_comp_self {t t' : M} {W : T.Obj} (e : t = t')
    (v : simpleObj T t' ⟶ W) :
    adjointHom (eqToHom (congrArg (simpleObj T) e) ≫ v) ≫
        eqToHom (congrArg (simpleObj T) e) ≫ v = adjointHom v ≫ v := by
  subst e
  simp

namespace Modular

variable {α : Type w} {pt : α → M × Bool}

/-- The junctions of a point, as plain junctions, resolve it. -/
theorem sum_adjointHom_rawVec_singleton (x : α) (h : M) :
    ∑ j : Σ a b c, T.V a b c, adjointHom (rawVec pt [x] [j] h) ≫ rawVec pt [x] [j] h =
      𝟙 (pointsObj T pt [x] ⊗ simpleObj T h) := by
  classical
  refine Eq.trans ?_ (sum_adjointHom_chainVec_comp (T := T) (pt := pt) [x] h)
  rw [← Fintype.sum_sigma (fun t : Σ g : M, Chain T pt [x] g h =>
    adjointHom (chainVec t.2) ≫ chainVec t.2)]
  refine (Fintype.sum_of_injective
    (fun t : Σ g : M, Chain T pt [x] g h =>
      Junction.raw (⟨pt x, t.1, t.2.1, t.2.2.1⟩ : Junction T)) ?_ _ _ ?_ fun t => ?_).symm
  · rintro ⟨g, k, φ, ⟨⟨⟩, hk⟩⟩ ⟨g', k', φ', ⟨⟨⟩, hk'⟩⟩ e
    obtain rfl : k = h := hk
    obtain rfl : k' = k := hk'
    have := Junction.raw_injective (T := T) (pt x) (a₁ := ⟨g, k', φ⟩) (a₂ := ⟨g', k', φ'⟩) e
    cases this
    rfl
  · intro j hj
    have h0 : rawVec pt [x] [j] h = 0 := by
      by_contra hne
      obtain ⟨g, c, hc⟩ := exists_of_rawVec_ne_zero hne rfl
      obtain ⟨k, φ, c⟩ := c
      exact hj ⟨⟨g, k, φ, c⟩, (List.cons.inj hc).1⟩
    rw [h0]
    simp
  · obtain ⟨g, k, φ, c⟩ := t
    have hc : chainJunctions (l := [x]) (⟨k, φ, c⟩ : Chain T pt [x] g h) =
        [Junction.raw (⟨pt x, g, k, φ⟩ : Junction T)] := rfl
    have key := rawVec_chain (l := [x]) (⟨k, φ, c⟩ : Chain T pt [x] g h)
    have htop := rawTop_chain (l := [x]) (⟨k, φ, c⟩ : Chain T pt [x] g h)
    rw [hc] at key htop
    rw [← key, simpleMap, dif_pos htop.symm]
    exact adjointHom_eqToHom_comp_self htop.symm _

/-- Two words of points with plain junctions, one outside the other, as one vector. -/
noncomputable def pairVec (v w : List α) (js ks : List (Σ a b c, T.V a b c)) (a : M) :
    simpleObj T (rawTop pt v js (rawTop pt w ks a)) ⟶
      (pointsObj T pt v ⊗ pointsObj T pt w) ⊗ simpleObj T a :=
  rawVec pt v js (rawTop pt w ks a) ≫ pointsObj T pt v ◁ rawVec pt w ks a ≫ (α_ _ _ _).inv

/-- A pair of vectors of two frames is a frame. -/
theorem sum_adjointHom_pairVec_comp {ι κ : Type*} [Fintype ι] [Fintype κ] {v w : List α}
    (js : ι → List (Σ a b c, T.V a b c)) (ks : κ → List (Σ a b c, T.V a b c))
    (hv : ∀ h, ∑ x, adjointHom (rawVec pt v (js x) h) ≫ rawVec pt v (js x) h =
      𝟙 (pointsObj T pt v ⊗ simpleObj T h))
    (hw : ∀ h, ∑ z, adjointHom (rawVec pt w (ks z) h) ≫ rawVec pt w (ks z) h =
      𝟙 (pointsObj T pt w ⊗ simpleObj T h)) (a : M) :
    ∑ q : ι × κ, adjointHom (pairVec v w (js q.1) (ks q.2) a) ≫
        pairVec (pt := pt) v w (js q.1) (ks q.2) a =
      𝟙 ((pointsObj T pt v ⊗ pointsObj T pt w) ⊗ simpleObj T a) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [pairVec, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_associator_inv,
    Category.assoc]
  simp only [← Preadditive.comp_sum]
  simp only [← Category.assoc (adjointHom (rawVec pt v _ _)), ← Preadditive.sum_comp]
  simp only [hv, Category.id_comp, ← whiskerLeft_comp_assoc]
  rw [← Preadditive.sum_comp, ← whiskerLeft_sum, hw]
  simp

/-- Stacked pairs of vectors are the vector of the stacked word. -/
theorem exists_stackVec_pairVec_eq : ∀ {m : ℕ} {ι : Fin m → Type*} (v w : Fin m → List α)
    (js ks : ∀ i, ι i → List (Σ a b c, T.V a b c))
    (_ : ∀ i x, (js i x).length = (v i).length ∧ (ks i x).length = (w i).length)
    (x : ∀ i, ι i) (a : M),
    ∃ h : stackTop (fun i x a => rawTop pt (v i) (js i x) (rawTop pt (w i) (ks i x) a)) x a =
        rawTop pt (stackWord fun i => v i ++ w i)
          (stackWord fun i => js i (x i) ++ ks i (x i)) a,
      stackVec (fun i x a => pairVec (pt := pt) (v i) (w i) (js i x) (ks i x) a) x a ≫
          (stackIso (fun y => pointObj T (pt y)) v w).hom ▷ simpleObj T a =
        eqToHom (congrArg (simpleObj T) h) ≫ rawVec pt (stackWord fun i => v i ++ w i)
          (stackWord fun i => js i (x i) ++ ks i (x i)) a
  | 0, ι, v, w, js, ks, _, x, a => ⟨rfl, by
      change (λ_ (simpleObj T a)).inv ≫ (𝟙 (𝟙_ T.Obj)) ▷ simpleObj T a =
        𝟙 (simpleObj T a) ≫ (λ_ (simpleObj T a)).inv
      simp⟩
  | m + 1, ι, v, w, js, ks, hl, x, a => by
    obtain ⟨h, ih⟩ := exists_stackVec_pairVec_eq (fun i => v i.castSucc)
      (fun i => w i.castSucc) (fun i => js i.castSucc) (fun i => ks i.castSucc)
      (fun i => hl i.castSucc) (fun i => x i.castSucc) a
    set vl := v (Fin.last m)
    set wl := w (Fin.last m)
    set R := stackWord fun i : Fin m => v i.castSucc ++ w i.castSucc
    set J := stackWord fun i : Fin m => js i.castSucc (x i.castSucc) ++ ks i.castSucc (x i.castSucc)
    obtain ⟨hj, hk⟩ := hl (Fin.last m) (x (Fin.last m))
    have hjk : (js _ (x (Fin.last m)) ++ ks _ (x (Fin.last m))).length = (vl ++ wl).length := by
      rw [List.length_append, List.length_append, hj, hk]
    have h₁ := rawTop_append (pt := pt) R J a hjk
    have h₂ : ∀ c, rawTop pt (vl ++ wl) (js _ (x (Fin.last m)) ++ ks _ (x (Fin.last m))) c =
        rawTop pt vl (js _ (x (Fin.last m))) (rawTop pt wl (ks _ (x (Fin.last m))) c) :=
      fun c => rawTop_append (pt := pt) wl (ks _ (x (Fin.last m))) c hj
    have htop : stackTop (fun i x a => rawTop pt (v i) (js i x) (rawTop pt (w i) (ks i x) a)) x a =
        rawTop pt ((vl ++ wl) ++ R) ((js _ (x (Fin.last m)) ++ ks _ (x (Fin.last m))) ++ J) a := by
      rw [h₁, h₂, ← h]
      rfl
    refine ⟨htop, ?_⟩
    -- the last layer, then the rest
    have hpair : ∀ c, pairVec (pt := pt) vl wl (js _ (x (Fin.last m))) (ks _ (x (Fin.last m))) c =
        eqToHom (congrArg (simpleObj T) (h₂ c).symm) ≫
          rawVec pt (vl ++ wl) (js _ (x (Fin.last m)) ++ ks _ (x (Fin.last m))) c ≫
            (appendIso (fun y => pointObj T (pt y)) vl wl).hom ▷ simpleObj T c := by
      intro c
      rw [pairVec, ← Category.comp_id (_ ▷ simpleObj T c), ← (α_ _ _ _).hom_inv_id,
        reassoc_of% rawVec_append (pt := pt) wl (ks _ (x (Fin.last m))) c hj]
      simp
      rfl
    have hall := rawVec_append (pt := pt) R J a hjk
    have key : ∀ {A Pr W Rw WR : T.Obj} {σ τ : M → M} {q q' t₀ : M} (h : q = q')
        (hστ : ∀ c, σ c = τ c) (e₀ : t₀ = τ q') (i : W ≅ Pr) (k : WR ≅ W ⊗ Rw) (u : A ⟶ Rw)
        (s : simpleObj T q ⟶ A ⊗ simpleObj T a) (r : simpleObj T q' ⟶ Rw ⊗ simpleObj T a)
        (g' : ∀ c, simpleObj T (σ c) ⟶ Pr ⊗ simpleObj T c)
        (g : ∀ c, simpleObj T (τ c) ⟶ W ⊗ simpleObj T c)
        (full : simpleObj T t₀ ⟶ WR ⊗ simpleObj T a) (e : σ q = t₀),
        (∀ c, g' c = eqToHom (congrArg (simpleObj T) (hστ c)) ≫ g c ≫ i.hom ▷ simpleObj T c) →
        s ≫ u ▷ simpleObj T a = eqToHom (congrArg (simpleObj T) h) ≫ r →
        full ≫ k.hom ▷ simpleObj T a ≫ (α_ _ _ _).hom =
          eqToHom (congrArg (simpleObj T) e₀) ≫ g q' ≫ W ◁ r →
        (g' q ≫ Pr ◁ s ≫ (α_ _ _ _).inv) ≫ ((i.inv ⊗ₘ u) ≫ k.inv) ▷ simpleObj T a =
          eqToHom (congrArg (simpleObj T) e) ≫ full := by
      intro A Pr W Rw WR σ τ q q' t₀ h hστ e₀ i k u s r g' g full e hg hs hfull
      subst h
      rw [eqToHom_refl, Category.id_comp] at hs
      have hf : full = eqToHom (congrArg (simpleObj T) e₀) ≫ g q ≫ W ◁ r ≫ (α_ _ _ _).inv ≫
          k.inv ▷ simpleObj T a := by
        rw [← reassoc_of% hfull, Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.hom_inv_id,
          id_whiskerRight, Category.comp_id]
      rw [hf, hg q, eqToHom_trans_assoc, ← hs, tensorHom_def, comp_whiskerRight]
      simp only [Category.assoc, whiskerLeft_comp]
      refine congrArg (eqToHom _ ≫ g q ≫ ·) ?_
      have hi : ∀ {Y : T.Obj}, i.hom ▷ Y ≫ i.inv ▷ Y = 𝟙 _ := fun {Y} => by
        rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
      calc _ = (i.hom ▷ simpleObj T q ≫ Pr ◁ s) ≫ i.inv ▷ (A ⊗ simpleObj T a) ≫
            W ◁ (u ▷ simpleObj T a) ≫ (α_ _ _ _).inv ≫ k.inv ▷ simpleObj T a := by monoidal
        _ = _ := by rw [← whisker_exchange, Category.assoc, reassoc_of% hi]
    exact key h (fun c => (h₂ c).symm) h₁
      (appendIso (fun y => pointObj T (pt y)) vl wl)
      (appendIso (fun y => pointObj T (pt y)) (vl ++ wl) R)
      (stackIso (fun y => pointObj T (pt y)) (fun i => v i.castSucc) fun i => w i.castSucc).hom
      (stackVec (fun i x a => pairVec (pt := pt) (v i.castSucc) (w i.castSucc) (js i.castSucc x)
        (ks i.castSucc x) a) (fun i => x i.castSucc) a) (rawVec pt R J a)
      (fun c => pairVec (pt := pt) vl wl (js _ (x (Fin.last m))) (ks _ (x (Fin.last m))) c)
      (fun c => rawVec pt (vl ++ wl) (js _ (x (Fin.last m)) ++ ks _ (x (Fin.last m))) c)
      (rawVec pt ((vl ++ wl) ++ R) ((js _ (x (Fin.last m)) ++ ks _ (x (Fin.last m))) ++ J) a)
      htop hpair ih hall

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) {dir : E → D} (p : P)

variable (dir) (lab : P → M)

/-- The vector of a visit at a dart beside the label `a`. -/
noncomputable def visitVec (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) (d : D)
    (i : Fin (L.visitCount p)) (a : M) :
    simpleObj T (rawTop (pointLabel L lab) (exitWord L dir p d i) (visitExitJunctions L arr d i)
        (rawTop (pointLabel L lab) (entryWord L dir p d i) (visitEntryJunctions L dep d i) a)) ⟶
      (pointsObj T (pointLabel L lab) (exitWord L dir p d i) ⊗
        pointsObj T (pointLabel L lab) (entryWord L dir p d i)) ⊗ simpleObj T a :=
  pairVec _ _ (visitExitJunctions L arr d i) (visitEntryJunctions L dep d i) a

/-- The amplitude of a visit at the root of its vertex, in the vectors of its junctions. -/
noncomputable def visitAmplitude [DecidableEq V]
    (F : ∀ (r : D) (i : Fin (L.visitCount p)),
      SplitFamily
        (pointsObj T (pointLabel L lab) (exitWord L dir p r i) ⊗
          pointsObj T (pointLabel L lab) (entryWord L dir p r i))
        (pointsObj T (pointLabel L lab) (exitWord L dir p (Γ.firstLeg dir r) i) ⊗
          pointsObj T (pointLabel L lab) (entryWord L dir p (Γ.firstLeg dir r) i))
        (pointsObj T (pointLabel L lab) (exitWord L dir p (Γ.secondLeg dir r) i) ⊗
          pointsObj T (pointLabel L lab) (entryWord L dir p (Γ.secondLeg dir r) i)))
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) (i : Fin (L.visitCount p)) :
    Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ :=
  ∑ r : D, if Γ.vert r = Γ.vert (L.entryPoint p i).1 ∧ Γ.IsRoot dir r then
    (F r i).frameMatrix (decide (dir (Γ.edge r) = r)) (visitVec L dir p lab dep arr r i)
      (visitVec L dir p lab dep arr (Γ.firstLeg dir r) i)
      (visitVec L dir p lab dep arr (Γ.secondLeg dir r) i)
  else 0

variable {dir lab p}

/-- The junctions of the exit and of the entry of a visit at a dart make a frame. -/
theorem sum_adjointHom_visitVec_comp (d : D) (i : Fin (L.visitCount p)) (a : M) :
    ∑ q : ({_u : Unit // (L.exitPoint (L.entryPoint p i)).1 = d} → Σ a b c, T.V a b c) ×
        ({_u : Unit // (L.entryPoint p i).1 = d} → Σ a b c, T.V a b c),
      adjointHom (pairVec (pt := pointLabel L lab) (exitWord L dir p d i) (entryWord L dir p d i)
          (if h : (L.exitPoint (L.entryPoint p i)).1 = d then [q.1 ⟨(), h⟩] else [])
          (if h : (L.entryPoint p i).1 = d then [q.2 ⟨(), h⟩] else []) a) ≫
        pairVec (exitWord L dir p d i) (entryWord L dir p d i)
          (if h : (L.exitPoint (L.entryPoint p i)).1 = d then [q.1 ⟨(), h⟩] else [])
          (if h : (L.entryPoint p i).1 = d then [q.2 ⟨(), h⟩] else []) a =
      𝟙 ((pointsObj T (pointLabel L lab) (exitWord L dir p d i) ⊗
        pointsObj T (pointLabel L lab) (entryWord L dir p d i)) ⊗ simpleObj T a) := by
  have key : ∀ (c : Prop) [Decidable c] (x : Γ.SidePoint L.mid L.corner) (h : M),
      (∑ f : {_u : Unit // c} → Σ a b c, T.V a b c,
        adjointHom (rawVec (pointLabel L lab) (if c then [x] else [])
            (if hc : c then [f ⟨(), hc⟩] else []) h) ≫
          rawVec (pointLabel L lab) (if c then [x] else [])
            (if hc : c then [f ⟨(), hc⟩] else []) h) =
        𝟙 (pointsObj T (pointLabel L lab) (if c then [x] else []) ⊗ simpleObj T h) := by
    intro c dc x h
    cases dc with
    | isTrue hc =>
      let e : ({_u : Unit // c} → Σ a b c, T.V a b c) ≃ Σ a b c, T.V a b c :=
        { toFun := fun f => f ⟨(), hc⟩
          invFun := fun j _ => j
          left_inv := fun f => funext fun u => congrArg f (Subtype.ext (Subsingleton.elim _ _))
          right_inv := fun _ => rfl }
      let : Decidable c := .isTrue hc
      rw [← e.symm.sum_comp]
      exact sum_adjointHom_rawVec_singleton x h
    | isFalse hc =>
      let : Decidable c := .isFalse hc
      refine (Fintype.sum_eq_single (fun u => (hc u.2).elim) fun f hf =>
        absurd (funext fun u => (hc u.2).elim) hf).trans ?_
      exact (congrArg (· ≫ (λ_ (simpleObj T h)).inv) (adjointHom_leftUnitor_inv _)).trans
        (Iso.hom_inv_id _)
  exact sum_adjointHom_pairVec_comp _ _
    (fun h => key _ (edgePoint L dir (L.exitPoint (L.entryPoint p i))) h)
    (fun h => key _ (edgePoint L dir (L.entryPoint p i)) h) a

end Modular

end LatticeConjectures
