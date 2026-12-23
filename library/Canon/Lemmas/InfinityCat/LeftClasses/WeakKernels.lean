import Canon.Lemmas.InfinityCat.LeftClasses.Sequence

/-!
# What dies in a colimit dies at a finite part

Assume that every morphism of the homotopy category has a weak kernel with it as weak cokernel.
For a shape obtained by attaching pieces, or as the union of a sequence, a morphism out of an
object that meets coproducts finitely and lifts along maps that is killed in the colimit over the
whole shape is killed by finitely many pieces, or at a finite stage.

## Main definitions and results

* `InfinityCat.LeftClass.HasWeakKernels`: weak kernels with the morphism as weak cokernel.
* `InfinityCat.LeftClass.exists_finset_kill_of_pieces`: finitely many pieces.
* `InfinityCat.LeftClass.exists_stage_kill`: a finite stage.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.LeftClass

open altSlice

/-- Every morphism `u` has a morphism `v` into its source that kills exactly the morphisms factoring
through `u`. -/
def HasWeakKernels (D : Type u) [Category D] [HasZeroMorphisms D] : Prop :=
  ∀ {B N : D} (u : B ⟶ N), ∃ (F : D) (v : F ⟶ B),
    ∀ (Z : D) (w : B ⟶ Z), v ≫ w = 0 ↔ ∃ t : N ⟶ Z, u ≫ t = w

/-- With weak kernels, a morphism to a stage of a sequence that is killed in every cocone of the
sequence is killed at a later stage. -/
private theorem exists_comp_stage_eq_zero {D : Type u} [Category.{u} D] [HasZeroMorphisms D]
    (hwk : HasWeakKernels D) {X : D} (hX : MeetsFinitely.{w} X) (hX' : LiftsAlong X)
    [Limits.HasColimitsOfShape (Discrete (ULift.{u} ℕ)) D] [HasBinaryCoproducts D]
    [Small.{w} (ULift.{u} ℕ)] {Q : ℕ → D} {T : ∀ n m, n ≤ m → (Q n ⟶ Q m)}
    (hT : ∀ n m k (h : n ≤ m) (h' : m ≤ k), T n m h ≫ T m k h' = T n k (h.trans h')) {n₀ : ℕ}
    {α : X ⟶ Q n₀} (hα : ∀ (Z : D) (f : ∀ n, Q n ⟶ Z),
      (∀ n, T n (n + 1) n.le_succ ≫ f (n + 1) = f n) → α ≫ f n₀ = 0) :
    ∃ (m : ℕ) (hm : n₀ ≤ m), α ≫ T n₀ m hm = 0 := by
  obtain ⟨S, ι, hι⟩ : ∃ (S : D) (ι : ∀ n, Q n ⟶ S), ∀ (Z : D) (f : ∀ n, Q n ⟶ Z),
      ∃ h : S ⟶ Z, ∀ n, ι n ≫ h = f n :=
    ⟨∐ fun j : ULift.{u} ℕ => Q j.down,
      fun n => Limits.Sigma.ι (fun j : ULift.{u} ℕ => Q j.down) ⟨n⟩,
      fun Z f => ⟨Limits.Sigma.desc fun j => f j.down, fun n => Limits.Sigma.ι_desc _ _⟩⟩
  let m : ∀ n, Q n ⨿ Q n ⟶ S := fun n => coprod.desc (ι n) (T n (n + 1) n.le_succ ≫ ι (n + 1))
  choose G v hv using fun n => hwk (coprod.desc (𝟙 (Q n)) (𝟙 (Q n)))
  let H : ULift.{u} ℕ → D := fun j => G j.down
  let g : ∐ H ⟶ S := Limits.Sigma.desc fun j => v j.down ≫ m j.down
  have hg : ∀ n, Limits.Sigma.ι H ⟨n⟩ ≫ g = v n ≫ m n := fun n => Limits.Sigma.ι_desc _ _
  obtain ⟨β, hβ⟩ := hX' _ _ g (α ≫ ι n₀) fun Z f hf => by
    refine (Category.assoc _ _ _).trans (hα Z (fun n => ι n ≫ f) fun n => ?_)
    have h0 : v n ≫ m n ≫ f = 0 := by rw [← Category.assoc, ← hg, Category.assoc, hf, comp_zero]
    obtain ⟨s, hs⟩ := (hv n _ _).1 h0
    have e₁ : s = ι n ≫ f := by simpa [m, coprod.inl_desc] using coprod.inl ≫= hs
    have e₂ : s = T n (n + 1) n.le_succ ≫ ι (n + 1) ≫ f := by
      simpa [m, coprod.inr_desc] using coprod.inr ≫= hs
    exact e₂.symm.trans e₁
  obtain ⟨s, hs⟩ := hX (ULift.{u} ℕ) inferInstance H (Cofan.mk (∐ H) (Limits.Sigma.ι H))
    (coproductIsCoproduct H) β
  let k := max n₀ ((s.sup fun j => j.down) + 1)
  refine ⟨k, le_max_left _ _, ?_⟩
  obtain ⟨h, hh'⟩ := hι (Q k) fun n => if hn : n ≤ k then T n k hn else 0
  have hh : ∀ n (hn : n ≤ k), ι n ≫ h = T n k hn := fun n hn => (hh' n).trans (dif_pos hn)
  rw [← hh n₀ (le_max_left _ _), ← Category.assoc, ← hβ, Category.assoc]
  refine hs _ (g ≫ h) fun ⟨n⟩ hn => ?_
  have hnk : n + 1 ≤ k :=
    (Nat.succ_le_succ (Finset.le_sup (f := fun j : ULift.{u} ℕ => j.down) hn)).trans
      (le_max_right _ _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) (hg n)).trans
    ((Category.assoc _ _ _).trans ((hv n _ _).2 ⟨T n k (n.le_succ.trans hnk), ?_⟩)))
  refine coprod.hom_ext ?_ ?_
  · simp [m, coprod.inl_desc, hh n (n.le_succ.trans hnk)]
  · simp [m, coprod.inr_desc, hh (n + 1) hnk, hT]

variable {C : SSet.{u}} [Quasicategory C]

/-- Classes of restrictions compose. -/
theorem cls_trans {A B L : SSet.{u}} (j : B ⟶ A) (i : A ⟶ L) {k : B ⟶ L} (e : j ≫ i = k)
    {p : L ⟶ C} {pA : A ⟶ C} {pB : B ⟶ C} (hi : i ≫ p = pA) (hj : j ≫ pA = pB) (hk : k ≫ p = pB)
    {cA : (altSlice pA) _⦋0⦌} (hcA : IsStronglyInitial cA) {cB : (altSlice pB) _⦋0⦌}
    (hcB : IsStronglyInitial cB) (τ : (altSlice p) _⦋0⦌) {z : C _⦋0⦌}
    (hτ : (altSlice.forget p).app _ τ = z) :
    cls hcB (app_map (restrictTo j hj) (restrictTo_forget j hj) cA) ≫
        cls hcA ((app_map (restrictTo i hi) (restrictTo_forget i hi) τ).trans hτ) =
      cls hcB ((app_map (restrictTo k hk) (restrictTo_forget k hk) τ).trans hτ) := by
  have h : (restrictTo j hj).app _ ((restrictTo i hi).app _ τ) = (restrictTo k hk).app _ τ :=
    congrArg (fun φ : altSlice p ⟶ altSlice pB => φ.app _ τ)
      (restrictTo_comp_eq i j e hi hj)
  rw [← cls_map (leftFibrations_forget pB) hcA hcB (restrictTo j hj) (restrictTo_forget j hj)
    ((app_map (restrictTo i hi) (restrictTo_forget i hi) τ).trans hτ)
    (app_map (restrictTo j hj) (restrictTo_forget j hj) cA)
    ((app_map (restrictTo j hj) (restrictTo_forget j hj) _).trans
      ((app_map (restrictTo i hi) (restrictTo_forget i hi) τ).trans hτ))]
  exact cls_congr hcB h _ _

/-- A cocone on a subshape whose class factors through the colimit over the shape extends to the
shape. -/
theorem exists_extend_of_cls {A L : SSet.{u}} (i : A ⟶ L) [Mono i] {p : L ⟶ C} {pA : A ⟶ C}
    (hi : i ≫ p = pA) {c : (altSlice p) _⦋0⦌} (hc : IsStronglyInitial c)
    {cA : (altSlice pA) _⦋0⦌} (hcA : IsStronglyInitial cA) {z : C _⦋0⦌}
    {τA : (altSlice pA) _⦋0⦌} (hτA : (altSlice.forget pA).app _ τA = z)
    (t : hoObj ((altSlice.forget p).app _ c) ⟶ hoObj z)
    (ht : cls hcA (app_map (restrictTo i hi) (restrictTo_forget i hi) c) ≫ t = cls hcA hτA) :
    ∃ (τ : (altSlice p) _⦋0⦌) (hτ : (altSlice.forget p).app _ τ = z),
      (restrictTo i hi).app _ τ = τA ∧ cls hc hτ = t := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_cls_eq (leftFibrations_forget p) hc t
  have hiρ := (app_map (restrictTo i hi) (restrictTo_forget i hi) ρ).trans hρ
  obtain ⟨d, hd⟩ := exists_edge_of_cls_eq (leftFibrations_forget pA) hcA hiρ hτA
    ((cls_map (leftFibrations_forget pA) hc hcA (restrictTo i hi) (restrictTo_forget i hi) hρ
      (app_map _ (restrictTo_forget i hi) c) hiρ).trans ht)
  obtain ⟨τ, hτ, e, he⟩ := exists_edge_from (leftFibrations_restrictTo i hi) (t := ρ) rfl d
  have hτz : (altSlice.forget p).app _ τ = z :=
    (app_map (restrictTo i hi) (restrictTo_forget i hi) τ).symm.trans
      ((congrArg ((altSlice.forget pA).app _) hτ).trans hτA)
  exact ⟨τ, hτz, hτ, (cls_eq_of_edge (leftFibrations_forget p) hc hρ hτz e
    ((congrArg (fun φ : altSlice p ⟶ C => φ.app _ e.edge) (restrictTo_forget i hi)).symm.trans
      ((congrArg ((altSlice.forget pA).app _) he).trans hd))).symm⟩

omit [Quasicategory C] in
/-- Cocones with one vertex that agree on the two parts of a pushout glue. -/
theorem exists_glue_pushout {A B D K : SSet.{u}} {f : B ⟶ A} {g : B ⟶ D} {r : A ⟶ K} {b : D ⟶ K}
    (sq : IsPushout f g r b) (p : K ⟶ C) (x : (altSlice (r ≫ p)) _⦋0⦌)
    (y : (altSlice (b ≫ p)) _⦋0⦌) {pB : B ⟶ C} (hA : f ≫ r ≫ p = pB) (hD : g ≫ b ≫ p = pB)
    (e : (restrictTo f hA).app _ x = (restrictTo g hD).app _ y) :
    ∃ τ : (altSlice p) _⦋0⦌, (restrictTo r (rfl : r ≫ p = _)).app _ τ = x := by
  obtain ⟨l, hl, -⟩ := (altSlice.isPullback_restrictTo sq (p := p) rfl rfl hA hD).exists_lift
    (yonedaEquiv.symm x) (yonedaEquiv.symm y)
    ((yonedaEquiv_symm_comp _ _).trans
      ((congrArg yonedaEquiv.symm e).trans (yonedaEquiv_symm_comp _ _).symm))
  exact ⟨yonedaEquiv l, by rw [← yonedaEquiv_comp, hl, Equiv.apply_symm_apply]⟩

omit [Quasicategory C] in
/-- Cocones on the summands of a coproduct with one vertex are the restrictions of one. -/
theorem exists_vertex_of_summands {J : Type u} (A : J → SSet.{u}) (p : ∐ A ⟶ C) {z : C _⦋0⦌}
    (x : ∀ j, (altSlice (Limits.Sigma.ι A j ≫ p)) _⦋0⦌)
    (hx : ∀ j, (altSlice.forget _).app _ (x j) = z) :
    ∃ g : (altSlice p) _⦋0⦌, (altSlice.forget p).app _ g = z ∧
      ∀ j, (restrictTo (Limits.Sigma.ι A j) rfl).app _ g = x j := by
  obtain ⟨g, hg, hgx⟩ := exists_glue_summands A p (fun j => rfl) (yonedaEquiv.symm z)
    (fun j => yonedaEquiv.symm (x j))
    (fun j => (yonedaEquiv_symm_comp _ _).trans (congrArg yonedaEquiv.symm (hx j)))
  exact ⟨yonedaEquiv g, by rw [← yonedaEquiv_comp, hg, Equiv.apply_symm_apply],
    fun j => by rw [← yonedaEquiv_comp, hgx, Equiv.apply_symm_apply]⟩

omit [Quasicategory C] in
/-- A vertex of the slice under a coproduct is determined by its restrictions and its point. -/
theorem vertex_ext_summands {J : Type u} (A : J → SSet.{u}) (p : ∐ A ⟶ C)
    (x y : (altSlice p) _⦋0⦌) (hv : (altSlice.forget p).app _ x = (altSlice.forget p).app _ y)
    (h : ∀ j, (restrictTo (Limits.Sigma.ι A j) rfl).app _ x =
      (restrictTo (Limits.Sigma.ι A j) (rfl : _ ≫ p = _)).app _ y) : x = y :=
  yonedaEquiv.symm.injective (altSlice.glue_ext (coproductIsCoproduct A) p _ _
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hv])
    fun j => comp_restrictTo_eq _ _ _ ((yonedaEquiv_symm_comp _ _).trans
      ((congrArg yonedaEquiv.symm (h j.as)).trans (yonedaEquiv_symm_comp _ _).symm)))

/-- Two members with one image, seen along two paths. -/
private theorem app_app_eq {X Y Z V W : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) {k : W ⟶ Y} {a : W ⟶ V} {b : V ⟶ Z} (e' : k ≫ g = a ≫ b)
    {d : SimplexCategoryᵒᵖ} {x : X.obj d} {y : W.obj d} {v : V.obj d} (hv : b.app d v = h.app d x)
    (hy : a.app d y = v) : g.app d (f.app d x) = g.app d (k.app d y) :=
  (congrArg (fun φ : X ⟶ Z => φ.app d x) e).trans (hv.symm.trans
    ((congrArg (b.app d) hy.symm).trans (congrArg (fun φ : W ⟶ Z => φ.app d y) e'.symm)))

variable [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory]
  (hwk : HasWeakKernels ((truncation 2).obj C).HomotopyCategory)
  {X : ((truncation 2).obj C).HomotopyCategory} (hX : MeetsFinitely.{w} X) (hX' : LiftsAlong X)

include hwk hX hX' in
/-- **Finitely many pieces.**  A morphism killed in the colimit over a shape obtained from `A` by
attaching pieces is killed in the colimit over each part containing `A` and the pieces of a finite
set. -/
theorem exists_finset_kill_of_pieces {A L : SSet.{u}} {J : Type u} [Small.{w} J]
    [Limits.HasColimitsOfShape (Discrete J) ((truncation 2).obj C).HomotopyCategory]
    {M N : J → SSet.{u}} (l : ∀ j, M j ⟶ N j) [∀ j, Mono (l j)]
    (hM : ∀ j (q : M j ⟶ C), ∃ c : (altSlice q) _⦋0⦌, IsStronglyInitial c)
    (hN : ∀ j (q : N j ⟶ C), ∃ c : (altSlice q) _⦋0⦌, IsStronglyInitial c)
    {t : ∐ M ⟶ A} {r : A ⟶ L} {b : ∐ N ⟶ L} (sq : IsPushout t (Limits.Sigma.map l) r b)
    (p : L ⟶ C) {c : (altSlice p) _⦋0⦌} (hc : IsStronglyInitial c)
    {a : (altSlice (r ≫ p)) _⦋0⦌} (ha : IsStronglyInitial a)
    (α : X ⟶ hoObj ((altSlice.forget (r ≫ p)).app _ a))
    (hα : α ≫ cls ha (app_map (restrictTo r rfl) (restrictTo_forget r rfl) c) = 0) :
    ∃ s : Finset J, ∀ (L₁ : SSet.{u}) (i : A ⟶ L₁) (k : L₁ ⟶ L) (hik : i ≫ k ≫ p = r ≫ p),
      i ≫ k = r → (∀ j ∈ s, ∃ x : N j ⟶ L₁, x ≫ k = Limits.Sigma.ι N j ≫ b) → Mono k →
        ∀ c₁ : (altSlice (k ≫ p)) _⦋0⦌, IsStronglyInitial c₁ →
          α ≫ cls ha (app_map (restrictTo i hik) (restrictTo_forget i hik) c₁) = 0 := by
  let tj := fun j => Limits.Sigma.ι M j ≫ t
  have hcomm : ∀ j, l j ≫ Limits.Sigma.ι N j ≫ b = tj j ≫ r := relativeCocones.piece_comm sq
  have hl : ∀ j, l j ≫ Limits.Sigma.ι N j ≫ b ≫ p = Limits.Sigma.ι M j ≫ t ≫ r ≫ p := fun j => by
    rw [reassoc_of% (hcomm j), Category.assoc]
  have htj : ∀ j, tj j ≫ r ≫ p = Limits.Sigma.ι M j ≫ t ≫ r ≫ p := fun j => Category.assoc _ _ _
  choose cM hcM using fun j => hM j (Limits.Sigma.ι M j ≫ t ≫ r ≫ p)
  choose cN hcN using fun j => hN j (Limits.Sigma.ι N j ≫ b ≫ p)
  let m := fun j => cls (hcM j) (app_map (restrictTo (tj j) (htj j)) (restrictTo_forget _ _) a)
  let u := fun j => cls (hcM j) (app_map (restrictTo (l j) (hl j)) (restrictTo_forget _ _) (cN j))
  choose F v hv using fun j => hwk (u j)
  let g : ∐ F ⟶ hoObj ((altSlice.forget (r ≫ p)).app _ a) :=
    Limits.Sigma.desc fun j => v j ≫ m j
  obtain ⟨β, hβ⟩ := hX' _ _ g α fun Z f hf => by
    obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
    obtain ⟨τA, hτA, rfl⟩ := exists_cls_eq (leftFibrations_forget (r ≫ p)) ha f
    have hρ : ∀ j, ∃ (ρ : (altSlice (Limits.Sigma.ι N j ≫ b ≫ p)) _⦋0⦌),
        (altSlice.forget _).app _ ρ = z ∧
          (restrictTo (l j) (hl j)).app _ ρ = (restrictTo (tj j) (htj j)).app _ τA := fun j => by
      have h0 : v j ≫ m j ≫ cls ha hτA = 0 := by
        simpa [g] using Limits.Sigma.ι F j ≫= hf
      obtain ⟨s, hs⟩ := (hv j _ _).1 h0
      obtain ⟨ρ, hρz, hρl, -⟩ := exists_extend_of_cls (l j) (hl j) (hcN j) (hcM j)
        ((app_map (restrictTo (tj j) (htj j)) (restrictTo_forget _ _) τA).trans hτA) s
        (hs.trans (cls_map (leftFibrations_forget _) ha (hcM j) (restrictTo (tj j) (htj j))
          (restrictTo_forget _ _) hτA (app_map _ (restrictTo_forget _ _) a) _).symm)
      exact ⟨ρ, hρz, hρl⟩
    choose ρ hρz hρl using hρ
    obtain ⟨y, hy, hyj⟩ := exists_vertex_of_summands N (b ≫ p) ρ hρz
    have hlb : Limits.Sigma.map l ≫ b ≫ p = t ≫ r ≫ p := ((reassoc_of% sq.w) p).symm
    obtain ⟨τ, hτ⟩ := exists_glue_pushout sq p τA y rfl hlb
      (vertex_ext_summands M (t ≫ r ≫ p) _ _
        ((app_map _ (restrictTo_forget _ _) _).trans
          (hτA.trans (hy.symm.trans (app_map _ (restrictTo_forget _ _) _).symm))) fun j => by
        have e₁ : restrictTo (Limits.Sigma.map l) hlb ≫ restrictTo (Limits.Sigma.ι M j) rfl =
            restrictTo (Limits.Sigma.ι N j) (rfl : _ ≫ b ≫ p = _) ≫ restrictTo (l j) (hl j) := by
          rw [restrictTo_comp, restrictTo_comp]
          exact restrictTo_congr (Limits.Sigma.ι_map _ _) _
        exact app_app_eq (restrictTo_comp _ _ _ _) e₁ (hρl j) (hyj j))
    have hτz : (altSlice.forget p).app _ τ = z :=
      (app_map (restrictTo r rfl) (restrictTo_forget r rfl) τ).symm.trans
        ((congrArg ((altSlice.forget (r ≫ p)).app _) hτ).trans hτA)
    rw [cls_congr ha hτ.symm hτA ((app_map _ (restrictTo_forget r rfl) τ).trans hτz),
      cls_map (leftFibrations_forget (r ≫ p)) hc ha (restrictTo r rfl) (restrictTo_forget r rfl) hτz
        (app_map _ (restrictTo_forget r rfl) c), ← Category.assoc, hα, zero_comp]
  obtain ⟨s, hs⟩ := hX J inferInstance F (Cofan.mk (∐ F) (Limits.Sigma.ι F))
    (coproductIsCoproduct F) β
  refine ⟨s, fun L₁ i k hik hikr hlift hk c₁ hc₁ => ?_⟩
  have := hk
  let h := cls ha (app_map (restrictTo i hik) (restrictTo_forget i hik) c₁)
  rw [← hβ, Category.assoc]
  refine hs _ (g ≫ h) fun j hj => ?_
  obtain ⟨x, hx⟩ := hlift j hj
  have hxp : x ≫ k ≫ p = Limits.Sigma.ι N j ≫ b ≫ p := by rw [reassoc_of% hx]
  have hlx : l j ≫ x = tj j ≫ i := (cancel_mono k).1 ((Category.assoc _ _ _).trans
    ((congrArg (l j ≫ ·) hx).trans ((hcomm j).trans ((congrArg (tj j ≫ ·) hikr.symm).trans
      (Category.assoc _ _ _).symm))))
  have hlxp : (l j ≫ x) ≫ k ≫ p = Limits.Sigma.ι M j ≫ t ≫ r ≫ p := by
    rw [Category.assoc, hxp, hl]
  have e : m j ≫ h = u j ≫ cls (hcN j) (app_map (restrictTo x hxp) (restrictTo_forget x hxp) c₁) :=
    (cls_trans (tj j) i hlx.symm hik (htj j) hlxp ha (hcM j) c₁ rfl).trans
      (cls_trans (l j) x rfl hxp (hl j) hlxp (hcN j) (hcM j) c₁ rfl).symm
  change Limits.Sigma.ι F j ≫ g ≫ h = 0
  rw [← Category.assoc, Limits.Sigma.ι_desc, Category.assoc, e]
  exact (hv j _ _).2 ⟨_, rfl⟩

section Stages

variable {F : ℕ ⥤ SSet.{u}} {cF : Cocone F} (hF : IsColimit cF)

omit [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
include hF in
/-- Classes on the stages that are compatible come from a cocone on the union. -/
theorem exists_vertex_of_stages (hmono : ∀ n : ℕ, Mono (F.map (homOfLE n.le_succ)))
    (q : cF.pt ⟶ C) {cn : ∀ n, (altSlice (cF.ι.app n ≫ q)) _⦋0⦌}
    (hcn : ∀ n, IsStronglyInitial (cn n)) {z : C _⦋0⦌}
    (f : ∀ n, hoObj ((altSlice.forget (cF.ι.app n ≫ q)).app _ (cn n)) ⟶ hoObj z)
    (hf : ∀ n, cls (hcn n) (app_map (restrictTo (F.map (homOfLE n.le_succ)) (cF.w_assoc _ q))
      (restrictTo_forget _ _) (cn (n + 1))) ≫ f (n + 1) = f n) :
    ∃ (τ : (altSlice q) _⦋0⦌) (hτ : (altSlice.forget q).app _ τ = z),
      ∀ n, cls (hcn n) ((app_map (restrictTo (cF.ι.app n) rfl) (restrictTo_forget _ rfl) τ).trans
        hτ) = f n := by
  let r : ∀ n, altSlice (cF.ι.app (n + 1) ≫ q) ⟶ altSlice (cF.ι.app n ≫ q) := fun n =>
    restrictTo (F.map (homOfLE n.le_succ)) (cF.w_assoc _ q)
  let S : ∀ n, Type u := fun n => {t : (altSlice (cF.ι.app n ≫ q)) _⦋0⦌ //
    ∃ ht : (altSlice.forget _).app _ t = z, cls (hcn n) ht = f n}
  have step : ∀ n (t : S n), ∃ t' : S (n + 1), (r n).app _ t'.1 = t.1 := fun n t => by
    obtain ⟨ht, htf⟩ := t.2
    have := hmono n
    obtain ⟨t', ht', ht'r, htf'⟩ := exists_extend_of_cls (F.map (homOfLE n.le_succ))
      (cF.w_assoc _ q) (hcn (n + 1)) (hcn n) ht (f (n + 1)) ((hf n).trans htf.symm)
    exact ⟨⟨t', ht', htf'⟩, ht'r⟩
  choose next hnext using step
  obtain ⟨t₀, ht₀, htf₀⟩ := exists_cls_eq (leftFibrations_forget _) (hcn 0) (f 0)
  let t : ∀ n, S n := fun n =>
    Nat.rec (motive := fun n => S n) ⟨t₀, ht₀, htf₀⟩ (fun n t => next n t) n
  let g : ∀ n, (Δ[0] : SSet.{u}) ⟶ altSlice (cF.ι.app n ≫ q) := fun n =>
    yonedaEquiv.symm (t n).1
  have hg : ∀ n, g (n + 1) ≫ r n = g n := fun n =>
    (yonedaEquiv_symm_comp _ _).trans (congrArg yonedaEquiv.symm (hnext n (t n)))
  have hmap : ∀ i k, g (i + k) ≫
      restrictTo (F.map (homOfLE (i.le_add_right k))) (cF.w_assoc _ q) = g i := fun i k => by
    induction k with
    | zero => exact (congrArg _ (restrictTo_eq_id (F.map_id i) _)).trans (Category.comp_id _)
    | succ k ih =>
      refine Eq.trans ?_ ih
      conv_rhs => rw [← hg (i + k)]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg _ (Eq.symm (restrictTo_comp_eq _ _ ?_ _ _))
      rw [← F.map_comp]
      rfl
  obtain ⟨G, hGv, hG⟩ := altSlice.exists_glue hF q (yonedaEquiv.symm z) g
    (fun n => (yonedaEquiv_symm_comp _ _).trans (congrArg yonedaEquiv.symm (t n).2.1))
    (fun i j e => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom e)
      exact hmap i k)
  have hτ : (altSlice.forget q).app _ (yonedaEquiv G) = z := by
    rw [← yonedaEquiv_comp, hGv, Equiv.apply_symm_apply]
  refine ⟨yonedaEquiv G, hτ, fun n => ?_⟩
  have e : (restrictTo (cF.ι.app n) rfl).app _ (yonedaEquiv G) = (t n).1 := by
    rw [← yonedaEquiv_comp, hG, Equiv.apply_symm_apply]
  exact (cls_congr (hcn n) e _ (t n).2.1).trans (t n).2.2

include hwk hX hX' hF in
/-- **A finite stage.**  A morphism to the colimit over a stage that is killed in the colimit over
the union is killed at a later stage. -/
theorem exists_stage_kill
    [Limits.HasColimitsOfShape (Discrete (ULift.{u} ℕ)) ((truncation 2).obj C).HomotopyCategory]
    [HasBinaryCoproducts ((truncation 2).obj C).HomotopyCategory] [Small.{w} (ULift.{u} ℕ)]
    (hmono : ∀ n : ℕ, Mono (F.map (homOfLE n.le_succ))) (q : cF.pt ⟶ C)
    {c : (altSlice q) _⦋0⦌} (hc : IsStronglyInitial c)
    {cn : ∀ n, (altSlice (cF.ι.app n ≫ q)) _⦋0⦌} (hcn : ∀ n, IsStronglyInitial (cn n)) (n₀ : ℕ)
    (α : X ⟶ hoObj ((altSlice.forget (cF.ι.app n₀ ≫ q)).app _ (cn n₀)))
    (hα : α ≫ cls (hcn n₀)
      (app_map (restrictTo (cF.ι.app n₀) rfl) (restrictTo_forget _ rfl) c) = 0) :
    ∃ (m : ℕ) (hm : n₀ ≤ m), α ≫ cls (hcn n₀) (app_map
      (restrictTo (F.map (homOfLE hm)) (cF.w_assoc _ q)) (restrictTo_forget _ _) (cn m)) = 0 := by
  refine exists_comp_stage_eq_zero hwk hX hX' (fun n m k h h' =>
    cls_trans (k := F.map (homOfLE (h.trans h'))) (F.map (homOfLE h)) (F.map (homOfLE h'))
      (F.map_comp _ _).symm (cF.w_assoc _ q) (cF.w_assoc _ q) (cF.w_assoc _ q) (hcn m) (hcn n)
      (cn k) rfl) fun Z f hf => ?_
  obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
  obtain ⟨τ, hτ, hτf⟩ := exists_vertex_of_stages hF hmono q hcn f hf
  rw [← hτf n₀, cls_map (leftFibrations_forget _) hc (hcn n₀) (restrictTo (cF.ι.app n₀) rfl)
      (restrictTo_forget _ rfl) hτ (app_map _ (restrictTo_forget _ rfl) c),
    ← Category.assoc, hα, zero_comp]

end Stages

end InfinityCat.LeftClass
