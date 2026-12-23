import Canon.Lemmas.InfinityCat.CoCartesianMarkedFibrewise

/-!
# Pairs of subcomplexes along which coCartesian sections extend

Let `p : X ⟶ S` be a map and `v : C ⟶ S`. For subcomplexes `P ≤ Q` of `C` we ask that maps over
`v` on `(P × T) ∪ (Q × T')` which send the edges with degenerate second component to coCartesian
edges extend to `Q × T`, for all `T' ⊆ T`: restriction of coCartesian sections from `Q` to `P` is
then a trivial fibration. These pairs compose, pass to unions, cancel on the left, are closed
under increasing sequences and are carried forward along maps that are bijective outside the
smaller subcomplex. This reduces the extension of coCartesian sections to cells.

## Main definitions and results

* `InfinityCat.MarkedPair.Extends`: the extension property of a pair.
* `InfinityCat.MarkedPair.Extends.trans`, `.sup`, `.cancel`, `.iSup_nat`, `.image`.
* `InfinityCat.MarkedPair.extends_iff_isStablyExtendable`: the comparison with extension from a
  simplicial subset.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S C T : SSet.{u}}

/-- Maps on the members of a family of simplicial subsets that agree on the common parts are
glued to a map on the union. -/
theorem exists_desc_iSup {Y B : SSet.{u}} {ι : Type*} (R : ι → B.Subcomplex)
    (f : ∀ i, (R i : SSet.{u}) ⟶ Y)
    (h : ∀ (i j : ι) (Δ : SimplexCategoryᵒᵖ) (x : B.obj Δ) (hi : x ∈ (R i).obj Δ)
      (hj : x ∈ (R j).obj Δ), (f i).app Δ ⟨x, hi⟩ = (f j).app Δ ⟨x, hj⟩) :
    ∃ k : ((⨆ i, R i : B.Subcomplex) : SSet.{u}) ⟶ Y,
      ∀ (i : ι) (Δ : SimplexCategoryᵒᵖ) (x : B.obj Δ) (hi : x ∈ (R i).obj Δ)
        (hk : x ∈ (⨆ i, R i : B.Subcomplex).obj Δ), k.app Δ ⟨x, hk⟩ = (f i).app Δ ⟨x, hi⟩ := by
  have hmem : ∀ {Δ} (x : ((⨆ i, R i : B.Subcomplex) : SSet.{u}).obj Δ),
      ∃ i, x.1 ∈ (R i).obj Δ := fun {Δ} x => by
    simpa [Subfunctor.iSup_obj] using x.2
  choose m hm using @hmem
  refine ⟨{ app := fun Δ => ↾fun x => (f (m x)).app Δ ⟨x.1, hm x⟩, naturality := ?_ },
    fun i Δ x hi hk => h _ _ _ _ (hm ⟨x, hk⟩) hi⟩
  intro Δ Δ' θ
  ext x
  exact (h _ (m x) Δ' (B.map θ x.1) (hm _) ((R (m x)).map θ (hm x))).trans
    (NatTrans.naturality_apply (f (m x)) θ ⟨x.1, hm x⟩)

namespace MarkedPair

/-- The simplices of `C ⊗ T` over `Q`. -/
abbrev over (T : SSet.{u}) (Q : C.Subcomplex) : (C ⊗ T).Subcomplex := Q.preimage (fst C T)

/-- The part of `Q ⊗ T` over `P` or over `T'`. -/
abbrev rim (P Q : C.Subcomplex) (T' : T.Subcomplex) : (C ⊗ T).Subcomplex :=
  over T Q ⊓ P.unionProd T'

theorem mem_rim {P Q : C.Subcomplex} {T' : T.Subcomplex} {Δ : SimplexCategoryᵒᵖ}
    {x : (C ⊗ T).obj Δ} :
    x ∈ (rim P Q T').obj Δ ↔ x.1 ∈ Q.obj Δ ∧ (x.2 ∈ T'.obj Δ ∨ x.1 ∈ P.obj Δ) :=
  and_congr Iff.rfl (Subcomplex.mem_unionProd_iff _ _ _)

/-- A map on a simplicial subset of `C ⊗ T` that lies over `v` and sends the edges with
degenerate second component to coCartesian ones. -/
structure IsMarkedOver (p : X ⟶ S) (v : C ⟶ S) {R : (C ⊗ T).Subcomplex}
    (f : (R : SSet.{u}) ⟶ X) : Prop where
  /-- The map lies over `v`. -/
  comp : f ≫ p = R.ι ≫ fst C T ≫ v
  /-- The edges in the direction of `C` go to coCartesian edges. -/
  edge : ∀ e : (R : SSet.{u}) _⦋1⦌, (∃ t, e.1.2 = T.σ 0 t) → IsCoCartesianEdge p (f.app _ e)

/-- CoCartesian sections over `P` extend to `Q`, relative to every inclusion of parameters. -/
def Extends (p : X ⟶ S) (v : C ⟶ S) (P Q : C.Subcomplex) : Prop :=
  P ≤ Q ∧ ∀ (T : SSet.{u}) (T' : T.Subcomplex) (f : (rim P Q T' : SSet.{u}) ⟶ X),
    IsMarkedOver p v f → ∃ F : (over T Q : SSet.{u}) ⟶ X, IsMarkedOver p v F ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ) (h : x ∈ (rim P Q T').obj Δ),
        F.app Δ ⟨x, h.1⟩ = f.app Δ ⟨x, h⟩

variable {p : X ⟶ S} {v : C ⟶ S}

theorem IsMarkedOver.app_eq {R : (C ⊗ T).Subcomplex} {f : (R : SSet.{u}) ⟶ X}
    (hf : IsMarkedOver p v f) {Δ : SimplexCategoryᵒᵖ} (x : (R : SSet.{u}).obj Δ) :
    p.app Δ (f.app Δ x) = v.app Δ x.1.1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app hf.comp Δ) x

theorem IsMarkedOver.of_le {R R' : (C ⊗ T).Subcomplex} (h : R ≤ R')
    {f : (R' : SSet.{u}) ⟶ X} (hf : IsMarkedOver p v f) :
    IsMarkedOver p v (Subcomplex.homOfLE h ≫ f) where
  comp := by rw [Category.assoc, hf.comp, Subcomplex.homOfLE_ι_assoc]
  edge e he := hf.edge ⟨e.1, h _ e.2⟩ he

/-- Marked maps that agree on the common part are glued to a marked map. -/
theorem IsMarkedOver.exists_glue {R R' : (C ⊗ T).Subcomplex} {f : (R : SSet.{u}) ⟶ X}
    {g : (R' : SSet.{u}) ⟶ X} (hf : IsMarkedOver p v f) (hg : IsMarkedOver p v g)
    (h : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ) (hx : x ∈ R.obj Δ) (hx' : x ∈ R'.obj Δ),
      f.app Δ ⟨x, hx⟩ = g.app Δ ⟨x, hx'⟩) :
    ∃ k : ((R ⊔ R' : (C ⊗ T).Subcomplex) : SSet.{u}) ⟶ X, IsMarkedOver p v k ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ) (hx : x ∈ R.obj Δ),
        k.app Δ ⟨x, Or.inl hx⟩ = f.app Δ ⟨x, hx⟩) ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ) (hx : x ∈ R'.obj Δ),
        k.app Δ ⟨x, Or.inr hx⟩ = g.app Δ ⟨x, hx⟩ := by
  obtain ⟨k, hk, hk'⟩ := exists_desc_sup R R' f g h
  refine ⟨k, ⟨?_, fun e he => ?_⟩, hk, hk'⟩
  · ext Δ ⟨x, hx | hx⟩
    · exact (congrArg (p.app Δ) (hk Δ x hx)).trans (hf.app_eq ⟨x, hx⟩)
    · exact (congrArg (p.app Δ) (hk' Δ x hx)).trans (hg.app_eq ⟨x, hx⟩)
  · obtain ⟨x, hx | hx⟩ := e
    · exact (congrArg (IsCoCartesianEdge p) (hk _ x hx)).mpr (hf.edge ⟨x, hx⟩ he)
    · exact (congrArg (IsCoCartesianEdge p) (hk' _ x hx)).mpr (hg.edge ⟨x, hx⟩ he)

namespace Extends

variable {P Q R : C.Subcomplex}

theorem le (h : Extends p v P Q) : P ≤ Q := h.1

theorem refl (P : C.Subcomplex) : Extends p v P P :=
  ⟨le_rfl, fun _ _ f hf => ⟨Subcomplex.homOfLE
    (fun _ _ hx => mem_rim.2 ⟨hx, Or.inr hx⟩) ≫ f, hf.of_le _, fun _ _ _ => rfl⟩⟩

/-- Extendable pairs compose. -/
theorem trans (h₁ : Extends p v P Q) (h₂ : Extends p v Q R) : Extends p v P R := by
  refine ⟨h₁.le.trans h₂.le, fun T T' f hf => ?_⟩
  have hPQ : rim P Q T' ≤ rim P R T' := fun _ _ hx => ⟨h₂.le _ hx.1, hx.2⟩
  obtain ⟨F, hF, hFf⟩ := h₁.2 T T' _ (hf.of_le hPQ)
  obtain ⟨k, hk, hkF, hkf⟩ := hF.exists_glue hf fun Δ x h h' => hFf Δ x ⟨h, h'.2⟩
  have hQR : rim Q R T' ≤ over T Q ⊔ rim P R T' := fun Δ x hx => by
    rcases (mem_rim.1 hx).2 with h | h
    · exact Or.inr (mem_rim.2 ⟨hx.1, Or.inl h⟩)
    · exact Or.inl h
  obtain ⟨G, hG, hGk⟩ := h₂.2 T T' _ (hk.of_le hQR)
  refine ⟨G, hG, fun Δ x hx => ?_⟩
  have hx' : x ∈ (rim Q R T').obj Δ :=
    mem_rim.2 ⟨hx.1, (mem_rim.1 hx).2.imp id (h₁.le _ ·)⟩
  exact (hGk Δ x hx').trans (hkf Δ x hx)

/-- A pair stays extendable after a union with a simplicial subset that meets the larger member
inside the smaller one. -/
theorem sup (h : Extends p v (P ⊓ R) R) : Extends p v P (P ⊔ R) := by
  refine ⟨le_sup_left, fun T T' f hf => ?_⟩
  have hR : rim (P ⊓ R) R T' ≤ rim P (P ⊔ R) T' := fun Δ x hx =>
    mem_rim.2 ⟨Or.inr hx.1, (mem_rim.1 hx).2.imp id fun h => h.1⟩
  obtain ⟨F, hF, hFf⟩ := h.2 T T' _ (hf.of_le hR)
  obtain ⟨k, hk, hkF, hkf⟩ := hF.exists_glue hf fun Δ x hx hx' => hFf Δ x
    (mem_rim.2 ⟨hx, (mem_rim.1 hx').2.imp id fun h => ⟨h, hx⟩⟩)
  have hle : over T (P ⊔ R) ≤ over T R ⊔ rim P (P ⊔ R) T' := by
    intro Δ x hx
    rcases hx with hP | hR
    · exact Or.inr (mem_rim.2 ⟨Or.inl hP, Or.inr hP⟩)
    · exact Or.inl hR
  exact ⟨_, hk.of_le hle, fun Δ x hx => hkf Δ x hx⟩

/-- The union of an increasing sequence of extendable pairs is extendable. -/
theorem iSup_nat {Q : ℕ → C.Subcomplex} (h : ∀ n, Extends p v (Q n) (Q (n + 1))) :
    Extends p v (Q 0) (⨆ n, Q n) := by
  refine ⟨le_iSup Q 0, fun T T' f hf => ?_⟩
  have hmono : Monotone Q := monotone_nat_of_le_succ fun n => (h n).le
  -- successive extensions
  have hrim : ∀ n, rim (Q 0) (Q n) T' ≤ rim (Q 0) (⨆ n, Q n) T' := fun n _ _ hx =>
    ⟨le_iSup Q n _ hx.1, hx.2⟩
  let Good : ∀ n, ((over T (Q n) : SSet.{u}) ⟶ X) → Prop := fun n F => IsMarkedOver p v F ∧
    ∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ) (hx : x ∈ (rim (Q 0) (Q n) T').obj Δ),
      F.app Δ ⟨x, hx.1⟩ = f.app Δ ⟨x, hrim n _ hx⟩
  have step : ∀ n (F : {F // Good n F}), ∃ G : {G // Good (n + 1) G},
      Subcomplex.homOfLE (S₁ := over T (Q n)) (S₂ := over T (Q (n + 1)))
        (fun _ _ hx => (h n).le _ hx) ≫ G.1 = F.1 := by
    rintro n ⟨F, hF, hFf⟩
    have hfn := hf.of_le (hrim (n + 1))
    obtain ⟨k, hk, hkF, hkf⟩ := hF.exists_glue hfn fun Δ x hx hx' =>
      hFf Δ x (mem_rim.2 ⟨hx, (mem_rim.1 hx').2⟩)
    have hle : rim (Q n) (Q (n + 1)) T' ≤ over T (Q n) ⊔ rim (Q 0) (Q (n + 1)) T' :=
      fun Δ x hx => by
        rcases (mem_rim.1 hx).2 with h | h
        · exact Or.inr (mem_rim.2 ⟨hx.1, Or.inl h⟩)
        · exact Or.inl h
    obtain ⟨G, hG, hGk⟩ := (h n).2 T T' _ (hk.of_le hle)
    refine ⟨⟨G, hG, fun Δ x hx => ?_⟩, ?_⟩
    · exact (hGk Δ x (mem_rim.2 ⟨hx.1,
        (mem_rim.1 hx).2.imp id (hmono (Nat.zero_le n) _ ·)⟩)).trans (hkf Δ x hx)
    · ext Δ ⟨x, hx⟩
      exact (hGk Δ x (mem_rim.2 ⟨(h n).le _ hx, Or.inr hx⟩)).trans (hkF Δ x hx)
  choose next hnext using step
  let base : {F // Good 0 F} := ⟨Subcomplex.homOfLE
    (fun _ _ hx => mem_rim.2 ⟨le_iSup Q 0 _ hx, Or.inr hx⟩) ≫ f, hf.of_le _, fun _ _ _ => rfl⟩
  let seq : ∀ n, {F // Good n F} := fun n => Nat.rec base next n
  have hseq : ∀ (a b : ℕ) (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ)
      (ha : x ∈ (over T (Q a)).obj Δ) (hb : x ∈ (over T (Q b)).obj Δ),
      (seq a).1.app Δ ⟨x, ha⟩ = (seq b).1.app Δ ⟨x, hb⟩ := by
    suffices hh : ∀ (a b : ℕ), a ≤ b → ∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ)
        (ha : x ∈ (over T (Q a)).obj Δ) (hb : x ∈ (over T (Q b)).obj Δ),
        (seq a).1.app Δ ⟨x, ha⟩ = (seq b).1.app Δ ⟨x, hb⟩ by
      intro a b Δ x ha hb
      rcases le_total a b with hab | hab
      · exact hh a b hab Δ x ha hb
      · exact (hh b a hab Δ x hb ha).symm
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intros; rfl
    | succ b hab ih =>
      intro Δ x ha hb
      have hb' : x ∈ (over T (Q b)).obj Δ := hmono hab _ ha
      exact (ih Δ x ha hb').trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (hnext b (seq b)) Δ) ⟨x, hb'⟩).symm
  obtain ⟨k, hk⟩ := exists_desc_iSup (fun n => over T (Q n)) (fun n => (seq n).1)
    fun a b => hseq a b
  have hle : over T (⨆ n, Q n) ≤ ⨆ n, over T (Q n) := (Subcomplex.preimage_iSup Q _).le
  have hval : ∀ (n : ℕ) (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ)
      (hx : x ∈ (over T (⨆ n, Q n)).obj Δ) (hn : x ∈ (over T (Q n)).obj Δ),
      (Subcomplex.homOfLE hle ≫ k).app Δ ⟨x, hx⟩ = (seq n).1.app Δ ⟨x, hn⟩ :=
    fun n Δ x hx hn => hk n Δ x hn _
  have hmem : ∀ {Δ} (x : (over T (⨆ n, Q n) : SSet.{u}).obj Δ),
      ∃ n, x.1.1 ∈ (Q n).obj Δ := fun {Δ} x => by
    have hh : x.1.1 ∈ (⨆ n, Q n : C.Subcomplex).obj Δ := x.2
    simpa [Subfunctor.iSup_obj] using hh
  refine ⟨Subcomplex.homOfLE hle ≫ k, ⟨?_, fun e he => ?_⟩, fun Δ x hx => ?_⟩
  · ext Δ x
    obtain ⟨n, hn⟩ := hmem x
    exact (congrArg (p.app Δ) (hval n Δ x.1 x.2 hn)).trans ((seq n).2.1.app_eq ⟨x.1, hn⟩)
  · obtain ⟨n, hn⟩ := hmem e
    exact (congrArg (IsCoCartesianEdge p) (hval n _ e.1 e.2 hn)).mpr
      ((seq n).2.1.edge ⟨e.1, hn⟩ he)
  · obtain ⟨n, hn⟩ := hmem ⟨x, hx.1⟩
    exact (hval n Δ x hx.1 hn).trans ((seq n).2.2 Δ x ⟨hn, hx.2⟩)

/-- Extendable pairs are carried forward along a map that is injective outside the smaller
member. -/
theorem image {C' : SSet.{u}} (φ : C' ⟶ C) {P' Q' : C'.Subcomplex} (hQ : Q = P ⊔ Q'.image φ)
    (hP' : Q' ⊓ P.preimage φ ≤ P') (hP : P' ≤ P.preimage φ)
    (hinj : ∀ (Δ : SimplexCategoryᵒᵖ) (x y : C'.obj Δ), x ∈ Q'.obj Δ → y ∈ Q'.obj Δ →
      φ.app Δ x = φ.app Δ y → x ∉ P'.obj Δ → x = y)
    (h : Extends p (φ ≫ v) P' Q') : Extends p v P Q := by
  subst hQ
  refine ⟨le_sup_left, fun T T' f hf => ?_⟩
  let r : (rim P' Q' T' : SSet.{u}) ⟶ (rim P (P ⊔ Q'.image φ) T' : SSet.{u}) :=
    Subcomplex.lift ((rim P' Q' T').ι ≫ φ ▷ T) (by
      rintro Δ _ ⟨x, rfl⟩
      exact mem_rim.2 ⟨Or.inr ⟨x.1.1, x.2.1, rfl⟩, (mem_rim.1 x.2).2.imp id (hP _ ·)⟩)
  have hr : IsMarkedOver p (φ ≫ v) (r ≫ f) :=
    ⟨by rw [Category.assoc, hf.comp]; rfl, fun e he => hf.edge (r.app _ e) he⟩
  obtain ⟨F', hF', hF'f⟩ := h.2 T T' _ hr
  have hQ' : ∀ {Δ} (x : (over T (P ⊔ Q'.image φ) : SSet.{u}).obj Δ), x.1.1 ∉ P.obj Δ →
      ∃ y : (over T Q' : SSet.{u}).obj Δ, φ.app Δ y.1.1 = x.1.1 ∧ y.1.2 = x.1.2 := by
    rintro Δ ⟨⟨c, t⟩, hx⟩ hn
    obtain ⟨y, hy, rfl⟩ := (hx.resolve_left hn : c ∈ (Q'.image φ).obj Δ)
    exact ⟨⟨(y, t), hy⟩, rfl, rfl⟩
  choose pre hpre₁ hpre₂ using @hQ'
  -- the value is independent of the preimage
  have huniq : ∀ {Δ} (y y' : (over T Q' : SSet.{u}).obj Δ), φ.app Δ y.1.1 ∉ P.obj Δ →
      φ.app Δ y.1.1 = φ.app Δ y'.1.1 → y.1.2 = y'.1.2 → y = y' := fun {Δ} y y' hn h₁ h₂ =>
    Subtype.ext (Prod.ext (hinj Δ _ _ y.2 y'.2 h₁ fun hy => hn (hP _ hy)) h₂)
  -- over `P` the extension is the given map
  have hPval : ∀ {Δ} (y : (over T Q' : SSet.{u}).obj Δ) (hy : φ.app Δ y.1.1 ∈ P.obj Δ)
      (hr' : (φ.app Δ y.1.1, y.1.2) ∈ (rim P (P ⊔ Q'.image φ) T').obj Δ),
      F'.app Δ y = f.app Δ ⟨_, hr'⟩ := fun {Δ} y hy _ =>
    hF'f Δ y.1 (mem_rim.2 ⟨y.2, Or.inr (hP' _ ⟨y.2, hy⟩)⟩)
  classical
  let val : ∀ Δ, (over T (P ⊔ Q'.image φ) : SSet.{u}).obj Δ → X.obj Δ := fun Δ x =>
    if hx : x.1.1 ∈ P.obj Δ then f.app Δ ⟨x.1, mem_rim.2 ⟨x.2, Or.inr hx⟩⟩
    else F'.app Δ (pre x hx)
  let F : (over T (P ⊔ Q'.image φ) : SSet.{u}) ⟶ X :=
    { app := fun Δ => ↾(val Δ)
      naturality := fun Δ Δ' θ => by
        ext x
        change val Δ' ((over T (P ⊔ Q'.image φ) : SSet.{u}).map θ x) = X.map θ (val Δ x)
        by_cases hx : x.1.1 ∈ P.obj Δ
        · have hθ : ((over T (P ⊔ Q'.image φ) : SSet.{u}).map θ x).1.1 ∈ P.obj Δ' := P.map θ hx
          simp only [val, dif_pos hx, dif_pos hθ]
          exact NatTrans.naturality_apply f θ ⟨x.1, mem_rim.2 ⟨x.2, Or.inr hx⟩⟩
        · simp only [val, dif_neg hx]
          rw [← NatTrans.naturality_apply F' θ]
          let y := (over T Q' : SSet.{u}).map θ (pre x hx)
          have hy₁ : φ.app Δ' y.1.1 = ((over T (P ⊔ Q'.image φ) : SSet.{u}).map θ x).1.1 :=
            (NatTrans.naturality_apply φ θ _).trans (congrArg (C.map θ) (hpre₁ x hx))
          have hy₂ : y.1.2 = ((over T (P ⊔ Q'.image φ) : SSet.{u}).map θ x).1.2 :=
            congrArg (T.map θ) (hpre₂ x hx)
          split_ifs with hθ
          · refine Eq.trans ?_ (hPval y (hy₁ ▸ hθ) (mem_rim.2
              ⟨Or.inl (hy₁ ▸ hθ), Or.inr (hy₁ ▸ hθ)⟩)).symm
            exact congrArg (fun z => f.app Δ' z) (Subtype.ext (Prod.ext hy₁.symm hy₂.symm))
          · refine congrArg (fun z => F'.app Δ' z) (huniq _ y ?_ ?_ ?_)
            · exact (hpre₁ _ hθ).symm ▸ hθ
            · exact (hpre₁ _ hθ).trans hy₁.symm
            · exact (hpre₂ _ hθ).trans hy₂.symm }
  refine ⟨F, ⟨?_, fun e he => ?_⟩, fun Δ x hx => ?_⟩
  · ext Δ x
    change p.app Δ (val Δ x) = v.app Δ x.1.1
    simp only [val]
    split_ifs with h
    · exact hf.app_eq _
    · exact (hF'.app_eq _).trans (congrArg (v.app Δ) (hpre₁ x h))
  · change IsCoCartesianEdge p (val _ e)
    simp only [val]
    split_ifs with h
    · exact hf.edge _ he
    · exact hF'.edge _ (he.imp fun t ht => (hpre₂ e h).trans ht)
  · change val Δ ⟨x, hx.1⟩ = _
    simp only [val]
    split_ifs with h
    · rfl
    · have hT : x.2 ∈ T'.obj Δ := (mem_rim.1 hx).2.resolve_right h
      refine (hF'f Δ _ (mem_rim.2 ⟨(pre ⟨x, hx.1⟩ h).2,
        Or.inl ((hpre₂ ⟨x, hx.1⟩ h).symm ▸ hT)⟩)).trans ?_
      exact congrArg (fun z => f.app Δ z)
        (Subtype.ext (Prod.ext (hpre₁ ⟨x, hx.1⟩ h) (hpre₂ ⟨x, hx.1⟩ h)))

/-- Extendable pairs cancel on the left: two extensions of the same data over `P` are joined by a
homotopy with invertible components, along which one of them is corrected by transport. -/
theorem cancel [Quasicategory S] (hp : IsCoCartesianFibration p) (h₁ : Extends p v P Q)
    (h₂ : Extends p v P R) (hQR : Q ≤ R) : Extends p v Q R := by
  refine ⟨hQR, fun T T' f hf => ?_⟩
  have hPR : rim P R T' ≤ rim Q R T' := fun _ _ hx =>
    mem_rim.2 ⟨hx.1, (mem_rim.1 hx).2.imp id (h₁.le _ ·)⟩
  obtain ⟨F, hF, hFf⟩ := h₂.2 T T' _ (hf.of_le hPR)
  have hQf : over T Q ≤ rim Q R T' := fun _ _ hx => mem_rim.2 ⟨hQR _ hx, Or.inr hx⟩
  have hQF : over T Q ≤ over T R := fun _ _ hx => hQR _ hx
  -- the two extensions are joined over the two points
  let e₀ := Subcomplex.ofSimplex (twoPoint.{u} false)
  let e₁ := Subcomplex.ofSimplex (twoPoint.{u} true)
  let T₂' : (T ⊗ twoPoints.{u}).Subcomplex := T'.unionProd (e₀ ⊔ e₁)
  have hT₂' : ∀ {Δ : SimplexCategoryᵒᵖ} {y : (T ⊗ twoPoints.{u}).obj Δ}, y ∈ T₂'.obj Δ ↔
      ((y.2 ∈ e₀.obj Δ ∨ y.2 ∈ e₁.obj Δ) ∨ y.1 ∈ T'.obj Δ) :=
    fun {Δ y} => Subcomplex.mem_unionProd_iff _ _ _
  let forget : C ⊗ (T ⊗ twoPoints.{u}) ⟶ C ⊗ T := C ◁ fst T twoPoints
  let R₀ : (C ⊗ (T ⊗ twoPoints.{u})).Subcomplex :=
    over _ Q ⊓ (P.unionProd (T'.unionProd e₀))
  let R₁ : (C ⊗ (T ⊗ twoPoints.{u})).Subcomplex :=
    over _ Q ⊓ ((⊥ : C.Subcomplex).unionProd ((⊥ : T.Subcomplex).unionProd e₁))
  let g₀ : (R₀ : SSet.{u}) ⟶ X :=
    Subcomplex.lift (R₀.ι ≫ forget) (by rintro Δ _ ⟨x, rfl⟩; exact hQF _ x.2.1) ≫ F
  let g₁ : (R₁ : SSet.{u}) ⟶ X :=
    Subcomplex.lift (R₁.ι ≫ forget) (by rintro Δ _ ⟨x, rfl⟩; exact hQf _ x.2.1) ≫ f
  have hedge : ∀ {x : (C ⊗ (T ⊗ twoPoints.{u})) _⦋1⦌},
      (∃ t, x.2 = (T ⊗ twoPoints.{u}).σ 0 t) → ∃ t, (forget.app _ x).2 = T.σ 0 t :=
    fun ⟨t, ht⟩ => ⟨t.1, congrArg Prod.fst ht⟩
  have hg₀ : IsMarkedOver p v g₀ :=
    ⟨by rw [Category.assoc, hF.comp]; rfl, fun e he => hF.edge ⟨_, _⟩ (hedge he)⟩
  have hg₁ : IsMarkedOver p v g₁ :=
    ⟨by rw [Category.assoc, hf.comp]; rfl, fun e he => hf.edge ⟨_, _⟩ (hedge he)⟩
  obtain ⟨k, hk, hk₀, hk₁⟩ := hg₀.exists_glue hg₁ fun Δ x h₀ h₁' => by
    have h₁'' : x.2.2 ∈ e₁.obj Δ := ((Subcomplex.mem_unionProd_iff _ _ _).1
      (((Subcomplex.mem_unionProd_iff _ _ _).1 h₁'.2).resolve_right fun h => h)).resolve_right
        fun h => h
    refine hFf Δ (forget.app Δ x) (mem_rim.2 ⟨hQR _ h₀.1, ?_⟩)
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h₀.2 with hy | hy
    · exact Or.inl (((Subcomplex.mem_unionProd_iff _ _ _).1 hy).resolve_left
        fun h => notMem_point_true h h₁'')
    · exact Or.inr hy
  have hle : rim P Q T₂' ≤ R₀ ⊔ R₁ := fun Δ x hx => by
    rcases (mem_rim.1 hx).2 with hy | hy
    · rcases hT₂'.1 hy with (hy | hy) | hy
      · exact Or.inl ⟨hx.1, (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hy)))⟩
      · exact Or.inr ⟨hx.1, (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hy)))⟩
      · exact Or.inl ⟨hx.1, (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hy)))⟩
    · exact Or.inl ⟨hx.1, (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hy)⟩
  obtain ⟨H, hH, hHk⟩ := h₁.2 _ T₂' _ (hk.of_le hle)
  -- the homotopy on the data of `f`, which is constant over `T'`
  let N := rim Q R T'
  let jmap : (Δ[1] : SSet.{u}) ⟶ twoPoints := SSet.yonedaEquiv.symm (pointEdge false true).edge
  let Qpart : (Δ[1] ⊗ (N : SSet.{u})).Subcomplex := (over T Q).preimage (snd _ _ ≫ N.ι)
  let Tpart : (Δ[1] ⊗ (N : SSet.{u})).Subcomplex :=
    T'.preimage (snd _ _ ≫ N.ι ≫ snd C T)
  let toH : (Qpart : SSet.{u}) ⟶ (over (T ⊗ twoPoints.{u}) Q : SSet.{u}) :=
    Subcomplex.lift (lift (Qpart.ι ≫ snd _ _ ≫ N.ι ≫ fst C T)
      (lift (Qpart.ι ≫ snd _ _ ≫ N.ι ≫ snd C T) (Qpart.ι ≫ fst _ _ ≫ jmap)))
      (by rintro Δ _ ⟨x, rfl⟩; exact x.2)
  obtain ⟨G', hG'Q, hG'T⟩ := exists_desc_sup Qpart Tpart (toH ≫ H)
    (Tpart.ι ≫ snd _ _ ≫ f) fun Δ x hq ht => by
    have hz : (toH.app Δ ⟨x, hq⟩).1 ∈ (rim P Q T₂').obj Δ := by
      refine mem_rim.2 ⟨hq, Or.inl (hT₂'.2 ?_)⟩
      exact Or.inr ht
    have hz₀ : (toH.app Δ ⟨x, hq⟩).1 ∈ R₀.obj Δ := by
      refine ⟨hq, (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ht)
    refine (hHk Δ _ hz).trans ((hk₀ Δ _ hz₀).trans ?_)
    exact hFf Δ x.2.1 (mem_rim.2 ⟨hQR _ hq, Or.inl (ht : x.2.1.2 ∈ T'.obj Δ)⟩)
  have hcover : ∀ {Δ : SimplexCategoryᵒᵖ} (x : (Δ[1] ⊗ (N : SSet.{u})).obj Δ),
      x ∈ (Qpart ⊔ Tpart).obj Δ := fun {Δ} x => by
    rcases (mem_rim.1 x.2.2).2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  let G : Δ[1] ⊗ (N : SSet.{u}) ⟶ X :=
    Subcomplex.lift (𝟙 _) (fun Δ x _ => hcover x) ≫ G'
  have hend : ∀ (ε : Fin 2) (c : Bool),
      jmap.app _ (stdSimplex.obj₀Equiv.symm ε) = twoPoint c →
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : (N : SSet.{u}).obj Δ),
        jmap.app Δ ((const (stdSimplex.obj₀Equiv.symm ε) :
          (N : SSet.{u}) ⟶ Δ[1]).app Δ x) ∈ (Subcomplex.ofSimplex (twoPoint.{u} c)).obj Δ := by
    intro ε c hc Δ x
    have hcomp : (const (stdSimplex.obj₀Equiv.symm ε) : (N : SSet.{u}) ⟶ Δ[1]) ≫ jmap =
        const (twoPoint c) := by
      rw [const_comp, hc]
    exact (congrArg (fun w => w ∈ (Subcomplex.ofSimplex (twoPoint.{u} c)).obj Δ)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp Δ) x)).mpr
      ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩)
  have hG₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ G =
      Subcomplex.homOfLE (S₁ := N) (S₂ := over T R) (fun _ _ hx => hx.1) ≫ F := by
    ext Δ x
    rcases hcover ((lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)).app Δ x) with h | h
    · refine (hG'Q Δ _ h).trans ?_
      have h₀ := hend 0 false ((yonedaEquiv_symm_app_zero _).trans
        (pointEdge false true).src_eq) Δ x
      have hq : x.1.1 ∈ Q.obj Δ := h
      exact (hHk Δ _ (mem_rim.2 ⟨hq, Or.inl (hT₂'.2 (Or.inl (Or.inl h₀)))⟩)).trans
        (hk₀ Δ _ ⟨hq, (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h₀)))⟩)
    · exact (hG'T Δ _ h).trans (hFf Δ x.1 (mem_rim.2 ⟨x.2.1, Or.inl h⟩)).symm
  have hG₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ G = f := by
    ext Δ x
    rcases hcover ((lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)).app Δ x) with h | h
    · refine (hG'Q Δ _ h).trans ?_
      have h₁' := hend 1 true ((yonedaEquiv_symm_app_one _).trans
        (pointEdge false true).tgt_eq) Δ x
      have hq : x.1.1 ∈ Q.obj Δ := h
      exact (hHk Δ _ (mem_rim.2 ⟨hq, Or.inl (hT₂'.2 (Or.inl (Or.inr h₁')))⟩)).trans
        (hk₁ Δ _ ⟨hq, (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h₁')))⟩)
    · exact hG'T Δ _ h
  have hGp : G ≫ p = Δ[1] ◁ N.ι ≫ snd _ _ ≫ fst C T ≫ v := by
    ext Δ x
    rcases hcover x with h | h
    · exact (congrArg (p.app Δ) (hG'Q Δ _ h)).trans (hH.app_eq _)
    · exact (congrArg (p.app Δ) (hG'T Δ _ h)).trans (hf.app_eq x.2)
  -- the components are invertible, so coCartesian
  have hGe : ∀ q : (N : SSet.{u}) _⦋0⦌, IsCoCartesianEdge p
      (G.app _ (stdSimplex.objEquiv.symm (𝟙 _), (N : SSet.{u}).σ 0 q)) := by
    intro q
    rcases (mem_rim.1 q.2).2 with h | h
    · have hk' : (stdSimplex.objEquiv.symm (𝟙 _), (N : SSet.{u}).σ 0 q) ∈ Tpart.obj _ :=
        T'.map _ h
      refine (congrArg (IsCoCartesianEdge p) (hG'T _ _ hk')).mpr ?_
      exact isCoCartesianEdge_app_σ hp.1 f q
    · have hk' : (stdSimplex.objEquiv.symm (𝟙 _), (N : SSet.{u}).σ 0 q) ∈ Qpart.obj _ :=
        (over T Q).map _ h
      let ψ : twoPoints ⟶ X := Subcomplex.lift
        (lift (const q.1.1) (lift (const q.1.2) (𝟙 twoPoints.{u})))
        (by
          rintro Δ _ ⟨x, rfl⟩
          exact Q.map _ h) ≫ H
      obtain ⟨I⟩ := nonempty_invStruct_pointEdge.{u} false true
      refine (congrArg (IsCoCartesianEdge p) (hG'Q _ _ hk')).mpr ?_
      refine (congrArg (IsCoCartesianEdge p) ?_).mp (isCoCartesianEdge_of_isInvertibleEdge hp.1
        ((pointEdge false true).map ψ) ⟨(I.map ψ).ofEq rfl⟩)
      refine congrArg (fun w => H.app _ w) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · exact const_app_one (A := twoPoints.{u}) q.1.1 (pointEdge false true).edge
      · exact const_app_one (A := twoPoints.{u}) q.1.2 (pointEdge false true).edge
      · exact (yonedaEquiv_symm_app_id _).symm
  -- the correction
  have hNR : N ≤ over T R := fun _ _ hx => hx.1
  have : Mono (Subcomplex.homOfLE hNR) := inferInstance
  obtain ⟨l, hlp, hlN, hl₀, hlE⟩ := hp.exists_transport_of_mono
    (Subcomplex.homOfLE hNR) F
    (snd _ _ ≫ (over T R).ι ≫ fst C T ≫ v) G
    (by rw [hF.comp]; rfl) (by rw [hGp]; rfl) hG₀
    (fun q => by
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const]
      exact hGe q)
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l,
    ⟨by rw [Category.assoc, hlp]; rfl, fun e he => ?_⟩, fun Δ x hx => ?_⟩
  · have hb : IsCoCartesianEdge p
        (l.app _ ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e)) := by
      have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ _) e
      refine (congrArg (IsCoCartesianEdge p) ?_).mp (hF.edge e he)
      refine h0.symm.trans (congrArg (fun w => l.app _ w) (Prod.ext ?_ rfl))
      exact const_app_one (A := (over T R : SSet.{u}))
        (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) e
    have hv' := isCoCartesianEdge_end_one hp.1 l e (fun i => by
      have h0 := hlE ((over T R : SSet.{u}).δ i e)
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at h0
      exact h0) hb
    refine (congrArg (fun w => IsCoCartesianEdge p (l.app _ w)) (Prod.ext ?_ rfl)).mp hv'
    exact (const_app_one (A := (over T R : SSet.{u}))
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) e).symm
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hlN Δ)
      ((lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (N : SSet.{u}))).app Δ ⟨x, hx⟩)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ Δ) ⟨x, hx⟩)

end Extends

/-- A pair with the largest member everything is extendable exactly when coCartesian sections
extend stably from the smaller member. -/
theorem extends_iff_isStablyExtendable {P : C.Subcomplex} :
    Extends p v P ⊤ ↔ IsStablyExtendable p P (Set.univ : Set (C _⦋1⦌)) v := by
  have hrim : ∀ {T : SSet.{u}} (T' : T.Subcomplex), rim P ⊤ T' = P.unionProd T' := fun T' => by
    ext Δ x
    exact ⟨fun h => h.2, fun h => ⟨Set.mem_univ _, h⟩⟩
  constructor
  · intro h T T' f hf hfM
    obtain ⟨F, hF, hFf⟩ := h.2 T T' (Subcomplex.homOfLE (hrim T').le ≫ f)
      ⟨by rw [Category.assoc, hf]; rfl, fun e he => hfM _ (Or.inl ⟨Set.mem_univ _, he⟩)⟩
    refine ⟨Subcomplex.lift (B := over T ⊤) (𝟙 _) (fun Δ x _ => Set.mem_univ _) ≫ F, ?_,
      by rw [Category.assoc, hF.comp]; rfl, fun e he => hF.edge ⟨e, Set.mem_univ _⟩ ?_⟩
    · ext Δ x
      exact hFf Δ x.1 ((hrim T').ge _ x.2)
    · rcases he with he | he
      · exact he.2
      · exact absurd he.1 (Set.notMem_empty _)
  · intro h
    refine ⟨le_top, fun T T' f hf => ?_⟩
    obtain ⟨F, hFf, hFp, hFM⟩ := h T T' (Subcomplex.homOfLE (hrim T').ge ≫ f)
      (by rw [Category.assoc, hf.comp]; rfl) (fun e he => by
        rcases he with he | he
        · exact hf.edge _ he.2
        · exact absurd he.1 (Set.notMem_empty _))
    refine ⟨(over T ⊤).ι ≫ F, ⟨by rw [Category.assoc, hFp], fun e he =>
      hFM e.1 (Or.inl ⟨Set.mem_univ _, he⟩)⟩, fun Δ x hx => ?_⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hFf Δ) ⟨x, hx.2⟩

end MarkedPair

end InfinityCat
