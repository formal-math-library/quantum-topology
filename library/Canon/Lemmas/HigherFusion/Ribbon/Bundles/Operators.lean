import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Maps
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.PullBack
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Operators

/-!
# Operators on constructible bundles

Families of constructible bundles over the simplex pull back along smooth maps of the parameters and
along the operators of the simplex.

## Main definitions

* `HigherFusion.ConstructibleBundle.pull`, `HigherFusion.ConstructibleBundle.reindex`: the two kinds
  of operators on bundles.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth isSmooth_fst isSmooth_snd)
open Region (face lower unzipMap unzipMap_mem unzipMap_mem_Ioc unzipMap_mem_face lower_unzipMap
  isSmooth_unzipMap lower_mem_face unzipMap_id unzipMap_comp)

variable {P Q : ParameterSpace} {m n q : ℕ}

/-- Framed maps pull back along smooth maps of the parameters to the parts of the families over sets
of parameters. -/
theorem FramedFamily.IsFramedMap.pullOver {Q' R R' : ParameterSpace} {W : FramedFamily Q}
    {W' : FramedFamily Q'} {ρ : Q.Point → Q'.Point} {C : Set Q.Point}
    {f : Q.Points W.dim → Fin W'.dim → ℝ}
    {F : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ} {g : R.Point → Q.Point}
    {g' : R'.Point → Q'.Point} {σ : R.Point → R'.Point} {D E : Set R.Point} {D' : Set R'.Point}
    (hf : W.IsFramedMap W' ρ C f F) (hg : IsSmooth g)
    (h : ∀ b ∈ E, g b ∈ C ∧ g' (σ b) = ρ (g b)) (hE : E ⊆ D) (hσ : MapsTo σ E D')
    (hW : W.wall ⊆ W.space) (hW' : W'.wall ⊆ W'.space) :
    ((W.pull g).inter {w | w.2 ∈ D}).IsFramedMap ((W'.pull g').inter {w | w.2 ∈ D'}) σ E
      ({w ∈ (W.pull g).space | w.2 ∈ E}.indicator fun w => f (w.1, g w.2))
      ({w ∈ (W.pull g).space | w.2 ∈ E}.indicator fun w => F (w.1, g w.2)) := by
  have H := (hf.pullOn hg h hW).inter (S := {w | w.2 ∈ D}) (S' := {w | w.2 ∈ D'})
    (fun _ _ => .of_forall fun _ => Iff.rfl) (fun _ _ => .of_forall fun _ => Iff.rfl)
      (fun w _ hw => iff_of_true (hE hw) (hσ hw)) (fun _ hw => hW hw) fun _ hw => hW' hw
  rw [indicator_indicator, indicator_indicator] at H
  exact (inter_eq_right.2 fun w hw => hE hw.2 : {w : R.Points W.dim | w.2 ∈ D} ∩
    {w ∈ (W.pull g).space | w.2 ∈ E} = {w ∈ (W.pull g).space | w.2 ∈ E}) ▸ H

namespace ConstructibleBundle

/-- The product of a smooth map of the parameters with a cube is smooth. -/
theorem isSmooth_pullParam {g : P.Point → Q.Point} (hg : IsSmooth g) (j : ℕ) :
    IsSmooth (P := P.prod (cube j)) (Q := Q.prod (cube j)) (Prod.map g id) :=
  (hg.comp (isSmooth_fst (Q := cube j))).prodMk contDiff_snd

/-- The family of bundles over the parameters `P` given by one over `Q`. -/
abbrev pull (X : ConstructibleBundle Q n) (g : P.Point → Q.Point) (hg : IsSmooth g) :
    ConstructibleBundle P n where
  unzip j := (X.unzip j).pull (Prod.map g id)
  link i j h w := X.link i j h (w.1, g w.2.1, w.2.2)
  frame i j h w := X.frame i j h (w.1, g w.2.1, w.2.2)
  isManifold j := (X.isManifold j).pull (isSmooth_pullParam hg j)
  isFibreBundle j := (X.isFibreBundle j).pull (isSmooth_pullParam hg j)
  isFramedMap i j h := (X.isFramedMap i j h).pull (isSmooth_pullParam hg j) (fun _ _ => rfl)
    (X.isManifold j).subset
  refl j _ hw := X.refl j _ hw
  trans i j k h h' _ hw := X.trans i j k h h' _ hw

variable (θ : Fin (m + 1) →o Fin (n + 1)) (X : ConstructibleBundle P n)

/-- The pull-back of an unzip along the map of the cubes of an operator of the simplex. -/
abbrev reindexFamily (j : Fin (m + 1)) : FramedFamily (P.prod (cube j)) :=
  (X.unzip (θ j)).pull (Prod.map id (unzipMap θ j))

/-- The points of this pull-back over the face towards the stratum `i`. -/
def reindexSet (i j : Fin (m + 1)) : Set ((P.prod (cube j)).Points (X.unzip (θ j)).dim) :=
  {w ∈ (X.reindexFamily θ j).space | w.2 ∈ {b | b.2 ∈ face i j}}

/-- The point of an unzip under a point of its pull-back. -/
def unzipPoint (j : Fin (m + 1)) {N : ℕ} (w : (P.prod (cube j)).Points N) :
    (P.prod (cube (θ j))).Points N :=
  (w.1, w.2.1, unzipMap θ j w.2.2)

/-- The identity leaves the points where they are. -/
theorem unzipPoint_id (j : Fin (n + 1)) {N : ℕ} (w : (P.prod (cube j)).Points N) :
    unzipPoint OrderHom.id j w = w :=
  Prod.ext rfl (Prod.ext rfl (unzipMap_id j w.2.2))

/-- The points under a composite. -/
theorem unzipPoint_comp {l : ℕ} (φ : Fin (l + 1) →o Fin (m + 1)) (j : Fin (l + 1)) {N : ℕ}
    (w : (P.prod (cube j)).Points N) :
    unzipPoint (θ.comp φ) j w = unzipPoint θ (φ j) (unzipPoint φ j w) :=
  Prod.ext rfl (Prod.ext rfl (unzipMap_comp θ φ j w.2.2))

/-- Projections to lower strata commute with operators. -/
theorem unzipPoint_lower {i j : Fin (m + 1)} (h : i ≤ j) {N N' : ℕ}
    (w : (P.prod (cube j)).Points N) (y : Fin N' → ℝ) :
    unzipPoint (P := P) θ i (y, w.2.1, lower h w.2.2) =
      (y, w.2.1, lower (θ.monotone h) (unzipMap θ j w.2.2)) :=
  Prod.ext rfl (Prod.ext rfl (lower_unzipMap θ h w.2.2).symm)

/-- The parameters of the point of an unzip depend smoothly on those of the point over it. -/
theorem isSmooth_unzipParam (j : Fin (m + 1)) :
    IsSmooth (P := P.prod (cube j)) (Q := P.prod (cube (θ j))) (Prod.map id (unzipMap θ j)) :=
  (isSmooth_fst (Q := cube j)).prodMk ((isSmooth_unzipMap θ j).comp isSmooth_snd)

/-- The restriction of a family of bundles along an operator of the simplex. -/
abbrev reindex : ConstructibleBundle P m where
  unzip j := (X.reindexFamily θ j).inter {w | w.2 ∈ overCube P j}
  link i j h := (X.reindexSet θ i j).indicator fun w =>
    X.link (θ i) (θ j) (θ.monotone h) (unzipPoint θ j w)
  frame i j h := (X.reindexSet θ i j).indicator fun w =>
    X.frame (θ i) (θ j) (θ.monotone h) (unzipPoint θ j w)
  isManifold j := by
    have h := ((X.isManifold (θ j)).pull (isSmooth_unzipParam θ j)).inter (C := overCube P j)
      (S := {w | w.2 ∈ overCube P j}) fun _ _ => Filter.Eventually.of_forall fun _ => Iff.rfl
    exact (congrArg _ (inter_eq_right.2 fun b hb => unzipMap_mem θ j hb)).mp h
  isFibreBundle j := ((X.isFibreBundle (θ j)).pull (isSmooth_unzipParam θ j)).inter
    (fun b hb => unzipMap_mem_Ioc θ j hb) fun w _ hw k => Ioc_subset_Icc_self (hw k)
  isFramedMap i j h := (X.isFramedMap (θ i) (θ j) (θ.monotone h)).pullOver
    (R := P.prod (cube j)) (R' := P.prod (cube i)) (g' := Prod.map id (unzipMap θ i))
    (σ := Prod.map id (lower h)) (D := overCube P j) (D' := overCube P i) (isSmooth_unzipParam θ j)
    (fun (b : (P.prod (cube j)).Point) hb => ⟨unzipMap_mem_face θ h hb,
      Prod.ext rfl (lower_unzipMap θ h b.2).symm⟩) (fun _ hb => hb.1)
    (fun _ hb => (lower_mem_face h hb).1) (X.isManifold (θ j)).subset (X.isManifold (θ i)).subset
  refl j w hw := by
    have hw' : w ∈ X.reindexSet θ j j := ⟨hw.1, hw.2, fun h => absurd h (lt_irrefl _)⟩
    have h := X.refl (θ j) _ hw.1
    exact ⟨(indicator_of_mem hw' _).trans h.1, fun t =>
      (congrFun (indicator_of_mem hw' _) t).trans (h.2 t)⟩
  trans i j k h h' w hw hi hj := by
    have hjk : w ∈ X.reindexSet θ j k := ⟨hw.1, hj⟩
    have hik : w ∈ X.reindexSet θ i k := ⟨hw.1, hi⟩
    have e : ∀ y : Fin (X.unzip (θ j)).dim → ℝ,
        unzipPoint (P := P) θ j (y, w.2.1, lower h' w.2.2) =
          (y, w.2.1, lower (θ.monotone h') (unzipMap θ k w.2.2)) := fun y =>
      Prod.ext rfl (Prod.ext rfl (lower_unzipMap θ h' w.2.2).symm)
    have hl := (X.isFramedMap (θ j) (θ k) (θ.monotone h')).mapsTo (unzipPoint θ k w) hw.1
      (unzipMap_mem_face θ h' hj)
    have hij : (X.link (θ j) (θ k) (θ.monotone h') (unzipPoint θ k w), w.2.1, lower h' w.2.2) ∈
        X.reindexSet θ i j := ⟨(congrArg (· ∈ (X.unzip (θ j)).space) (e _)).mpr hl,
      lower_mem_face h' hi⟩
    have H := X.trans _ _ _ (θ.monotone h) (θ.monotone h') (unzipPoint θ k w) hw.1
      (unzipMap_mem_face θ (h.trans h') hi) (unzipMap_mem_face θ h' hj)
    simp only [indicator_of_mem hjk, indicator_of_mem hik, indicator_of_mem hij, e]
    exact H

/-- The link maps of a restriction. -/
theorem reindex_of_mem {i j : Fin (m + 1)} (h : i ≤ j)
    {w : (P.prod (cube j)).Points (X.unzip (θ j)).dim} (hw : w ∈ X.reindexSet θ i j) :
    (X.reindex θ).link i j h w = X.link (θ i) (θ j) (θ.monotone h) (unzipPoint θ j w) ∧
      (X.reindex θ).frame i j h w = X.frame (θ i) (θ j) (θ.monotone h) (unzipPoint θ j w) :=
  ⟨indicator_of_mem hw fun w => X.link (θ i) (θ j) (θ.monotone h) (unzipPoint θ j w),
    indicator_of_mem hw fun w => X.frame (θ i) (θ j) (θ.monotone h) (unzipPoint θ j w)⟩

variable {X} in
/-- Bundles in the same spaces with the same unzips, and with the same frames, link maps and
homotopies of frames on them, are equal. -/
theorem ext_of_mem (Y : ConstructibleBundle P n)
    {S T : ∀ j : Fin (n + 1), Set ((P.prod (cube j)).Points (X.unzip j).dim)}
    {A : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (X.unzip j).dim →
      Matrix (Fin 3) (Fin (X.unzip j).dim) ℝ}
    {l : ∀ i j : Fin (n + 1), i ≤ j → (P.prod (cube j)).Points (X.unzip j).dim →
      Fin (X.unzip i).dim → ℝ}
    {F : ∀ i j : Fin (n + 1), i ≤ j → (P.prod (cube j)).Points (X.unzip j).dim → unitInterval →
      Matrix (Fin 3) (Fin 3) ℝ} {h₁ h₂ h₃ h₄ h₅}
    (hY : Y = ⟨fun j => ⟨(X.unzip j).dim, S j, T j, A j⟩, l, F, h₁, h₂, h₃, h₄, h₅⟩)
    (hS : ∀ j w, w ∈ (X.unzip j).space ↔ w ∈ S j) (hT : ∀ j w, w ∈ (X.unzip j).wall ↔ w ∈ T j)
    (hA : ∀ j, ∀ w ∈ S j, (X.unzip j).frame w = A j w)
    (H : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ S j, w.2.2 ∈ face i j →
      X.link i j h w = l i j h w ∧ X.frame i j h w = F i j h w) : X = Y := by
  have hA' : ∀ j w, (X.unzip j).frame w = A j w := fun j w => by
    by_cases hw : w ∈ S j
    · exact hA j w hw
    · exact ((X.isManifold j).eq_zero w fun h => hw ((hS j w).1 h)).trans ((h₁ j).eq_zero w hw).symm
  have H' : ∀ i j h w, X.link i j h w = l i j h w ∧ X.frame i j h w = F i j h w := fun i j h w => by
    by_cases hw : w ∈ S j ∧ w.2.2 ∈ face i j
    · exact H i j h w hw.1 hw.2
    · have k₁ := (X.isFramedMap i j h).eq_zero w fun k => hw ⟨(hS j w).1 k.1, k.2⟩
      have k₂ := (h₃ i j h).eq_zero w hw
      exact ⟨k₁.1.trans k₂.1.symm, k₁.2.trans k₂.2.symm⟩
  exact hY ▸ ConstructibleBundle.ext (funext fun j => FramedFamily.ext rfl
    (heq_of_eq (Set.ext (hS j))) (heq_of_eq (Set.ext (hT j))) (heq_of_eq (funext (hA' j))))
    (heq_of_eq (funext fun i => funext fun j => funext fun h => funext fun w => (H' i j h w).1))
    (heq_of_eq (funext fun i => funext fun j => funext fun h => funext fun w => (H' i j h w).2))

/-- Restriction along the identity changes nothing. -/
theorem reindex_id : X.reindex OrderHom.id = X := by
  have e := fun (j : Fin (n + 1)) w => unzipPoint_id (P := P) j (N := (X.unzip j).dim) w
  refine ext_of_mem X (hY := rfl) (fun j w => ?_) (fun j w => ?_) (fun j w hw => ?_)
    fun i j h w hw hi => ?_
  · exact ⟨fun h => (congrArg (· ∈ (X.unzip j).space) (e j w)).mp h.1,
      fun h => ⟨(congrArg (· ∈ (X.unzip j).space) (e j w)).mpr h,
        mem_overCube (X := X) h⟩⟩
  · exact ⟨fun h => (congrArg (· ∈ (X.unzip j).wall) (e j w)).mp h.1,
      fun h => ⟨(congrArg (· ∈ (X.unzip j).wall) (e j w)).mpr h,
        mem_overCube (X := X) ((X.isManifold j).subset h)⟩⟩
  · exact (indicator_of_mem (s := {w | w.2 ∈ overCube P j}) (mem_overCube hw)
      (X.reindexFamily OrderHom.id j).frame).trans (congrArg (X.unzip j).frame (e j w))
  · have H := X.reindex_of_mem OrderHom.id h (w := w)
      ⟨(congrArg (· ∈ (X.unzip j).space) (e j w)).mpr hw, hi⟩
    exact ⟨H.1.trans (congrArg (X.link i j h) (e j w)),
      H.2.trans (congrArg (X.frame i j h) (e j w))⟩

/-- Restriction in two steps is restriction along the composite. -/
theorem reindex_comp {l : ℕ} (φ : Fin (l + 1) →o Fin (m + 1)) :
    X.reindex (θ.comp φ) = (X.reindex θ).reindex φ := by
  have e := fun j w => unzipPoint_comp (P := P) θ φ j (N := (X.unzip (θ (φ j))).dim) w
  refine ext_of_mem ((X.reindex θ).reindex φ) (hY := rfl) (fun j w => ?_) (fun j w => ?_)
    (fun j w hw => ?_) fun i j h w hw hi => ?_
  · exact and_congr_left fun hw => (iff_of_eq (congrArg (· ∈ (X.unzip (θ (φ j))).space)
      (e j w))).trans (and_iff_left (unzipMap_mem φ j hw)).symm
  · exact and_congr_left fun hw => (iff_of_eq (congrArg (· ∈ (X.unzip (θ (φ j))).wall)
      (e j w))).trans (and_iff_left (unzipMap_mem φ j hw)).symm
  · have h₁ := indicator_of_mem (s := {w | w.2 ∈ overCube P j}) hw.2
      (X.reindexFamily (θ.comp φ) j).frame
    have h₂ := indicator_of_mem (s := {w | w.2 ∈ overCube P j}) hw.2
      ((X.reindex θ).reindexFamily φ j).frame
    have h₃ := indicator_of_mem (s := {w | w.2 ∈ overCube P (φ j)}) hw.1.2
      (X.reindexFamily θ (φ j)).frame
    exact h₁.trans ((congrArg (X.unzip (θ (φ j))).frame (e j w)).trans (h₂.trans h₃).symm)
  · have hw₃ : unzipPoint φ j w ∈ X.reindexSet θ (φ i) (φ j) :=
      ⟨hw.1.1, unzipMap_mem_face φ h hi⟩
    have H₁ := X.reindex_of_mem (θ.comp φ) h (w := w)
      ⟨(congrArg (· ∈ (X.unzip (θ (φ j))).space) (e j w)).mpr hw.1.1, hi⟩
    have H₂ := (X.reindex θ).reindex_of_mem φ h (w := w) ⟨hw.1, hi⟩
    have H₃ := X.reindex_of_mem θ (φ.monotone h) hw₃
    exact ⟨(H₁.1.trans (congrArg (X.link (θ (φ i)) (θ (φ j)) _) (e j w))).trans
      (H₂.1.trans H₃.1).symm, (H₁.2.trans (congrArg (X.frame (θ (φ i)) (θ (φ j)) _) (e j w))).trans
        (H₂.2.trans H₃.2).symm⟩

namespace Chain

/-- The chain of families over the parameters `P` given by one over `Q`. -/
def pull (c : Chain Q q n) (g : P.Point → Q.Point) (hg : IsSmooth g) : Chain P q n where
  bundle a := (c.bundle a).pull g hg
  iso a b j w := c.iso a b j (w.1, g w.2.1, w.2.2)
  isoFrame a b j w := c.isoFrame a b j (w.1, g w.2.1, w.2.2)
  isFramedMap a b j := (c.isFramedMap a b j).pull (isSmooth_pullParam hg j) (fun _ _ => rfl)
    ((c.bundle a).isManifold j).subset
  refl a j _ hw := c.refl a j _ hw
  trans a b d j _ hw := c.trans a b d j _ hw
  link a b i j h _ hw := c.link a b i j h _ hw

/-- Some of the bundles of a chain. -/
def select {p : ℕ} (β : Fin (p + 1) → Fin (q + 1)) (c : Chain P q n) : Chain P p n where
  bundle a := c.bundle (β a)
  iso a b := c.iso (β a) (β b)
  isoFrame a b := c.isoFrame (β a) (β b)
  isFramedMap a b := c.isFramedMap (β a) (β b)
  refl a := c.refl (β a)
  trans a b d := c.trans (β a) (β b) (β d)
  link a b := c.link (β a) (β b)

variable (c : Chain P q n)

/-- The points of a restriction of an unzip of a chain. -/
abbrev reindexSpace (a : Fin (q + 1)) (j : Fin (m + 1)) :
    Set ((P.prod (cube j)).Points ((c.bundle a).unzip (θ j)).dim) :=
  (((c.bundle a).reindex θ).unzip j).space

/-- The isomorphisms of a restriction. -/
def reindexIso (a b : Fin (q + 1)) (j : Fin (m + 1)) :
    (P.prod (cube j)).Points ((c.bundle a).unzip (θ j)).dim →
      Fin ((c.bundle b).unzip (θ j)).dim → ℝ :=
  (c.reindexSpace θ a j).indicator fun w => c.iso a b (θ j) (unzipPoint θ j w)

/-- The homotopies of frames of the isomorphisms of a restriction. -/
def reindexIsoFrame (a b : Fin (q + 1)) (j : Fin (m + 1)) :
    (P.prod (cube j)).Points ((c.bundle a).unzip (θ j)).dim → unitInterval →
      Matrix (Fin 3) (Fin 3) ℝ :=
  (c.reindexSpace θ a j).indicator fun w => c.isoFrame a b (θ j) (unzipPoint θ j w)

/-- The isomorphisms of a restriction on the unzips. -/
theorem reindexIso_of_mem (a b : Fin (q + 1)) {j : Fin (m + 1)}
    {w : (P.prod (cube j)).Points ((c.bundle a).unzip (θ j)).dim} (hw : w ∈ c.reindexSpace θ a j) :
    c.reindexIso θ a b j w = c.iso a b (θ j) (unzipPoint θ j w) ∧
      c.reindexIsoFrame θ a b j w = c.isoFrame a b (θ j) (unzipPoint θ j w) :=
  ⟨indicator_of_mem hw fun w => c.iso a b (θ j) (unzipPoint θ j w),
    indicator_of_mem hw fun w => c.isoFrame a b (θ j) (unzipPoint θ j w)⟩

/-- The isomorphisms of a restriction lead to the unzips. -/
theorem reindexIso_mem (a b : Fin (q + 1)) {j : Fin (m + 1)}
    {w : (P.prod (cube j)).Points ((c.bundle a).unzip (θ j)).dim} (hw : w ∈ c.reindexSpace θ a j) :
    (c.reindexIso θ a b j w, w.2) ∈ c.reindexSpace θ b j := by
  rw [(c.reindexIso_of_mem θ a b hw).1]
  exact ⟨(c.isFramedMap a b (θ j)).mapsTo (unzipPoint θ j w) hw.1 (unzipMap_mem θ j hw.2), hw.2⟩

/-- The restriction of a chain along an operator of the simplex. -/
def reindex : Chain P q m where
  bundle a := (c.bundle a).reindex θ
  iso := c.reindexIso θ
  isoFrame := c.reindexIsoFrame θ
  isFramedMap a b j := (c.isFramedMap a b (θ j)).pullOver (R' := P.prod (cube j))
    (g' := Prod.map id (unzipMap θ j)) (σ := id) (D := overCube P j) (D' := overCube P j)
    (isSmooth_unzipParam θ j) (fun _ hb => ⟨unzipMap_mem θ j hb, rfl⟩) Subset.rfl (fun _ hb => hb)
    ((c.bundle a).isManifold (θ j)).subset ((c.bundle b).isManifold (θ j)).subset
  refl a j w hw := by
    have h := c.reindexIso_of_mem θ a a hw
    rw [h.1, h.2]
    exact c.refl a (θ j) _ hw.1
  trans a b d j w hw := by
    have h₁ := c.reindexIso_of_mem θ a b hw
    have h₂ := c.reindexIso_of_mem θ a d hw
    have h₃ := c.reindexIso_of_mem θ b d (c.reindexIso_mem θ a b hw)
    rw [h₃.1, h₃.2, h₁.1, h₁.2, h₂.1, h₂.2]
    exact c.trans a b d (θ j) _ hw.1
  link a b i j h w hw hi := by
    have hb := c.reindexIso_mem θ a b hw
    have h₁ := c.reindexIso_of_mem θ a b hw
    have h₂ := (c.bundle b).reindex_of_mem θ h (w := (c.reindexIso θ a b j w, w.2)) ⟨hb.1, hi⟩
    have h₃ := (c.bundle a).reindex_of_mem θ h (w := w) ⟨hw.1, hi⟩
    have h₄ := c.reindexIso_of_mem θ a b
      (w := (((c.bundle a).reindex θ).link i j h w, w.2.1, lower h w.2.2))
      ((((c.bundle a).reindex θ).isFramedMap i j h).mapsTo w hw hi)
    rw [h₂.1, h₂.2, h₄.1, h₄.2, h₁.1, h₁.2, h₃.1, h₃.2, unzipPoint_lower]
    exact c.link a b (θ i) (θ j) (θ.monotone h) _ hw.1 (unzipMap_mem_face θ h hi)

/-- Restriction along the identity changes nothing. -/
theorem reindex_id : c.reindex OrderHom.id = c := by
  have H : ∀ (a b : Fin (q + 1)) (j : Fin (n + 1))
      (w : (P.prod (cube j)).Points ((c.bundle a).unzip j).dim),
      c.reindexIso OrderHom.id a b j w = c.iso a b j w ∧
        c.reindexIsoFrame OrderHom.id a b j w = c.isoFrame a b j w := fun a b j w => by
    have e := unzipPoint_id j w
    by_cases hw : w ∈ c.reindexSpace OrderHom.id a j
    · have h := c.reindexIso_of_mem OrderHom.id a b hw
      exact ⟨h.1.trans (congrArg (c.iso a b j) e), h.2.trans (congrArg (c.isoFrame a b j) e)⟩
    · have h := (c.isFramedMap a b j).eq_zero w fun h =>
        hw ⟨(congrArg (· ∈ ((c.bundle a).unzip j).space) e).mpr h.1, h.2⟩
      exact ⟨(indicator_of_notMem hw _).trans h.1.symm, (indicator_of_notMem hw _).trans h.2.symm⟩
  exact Chain.ext (funext fun a => (c.bundle a).reindex_id)
    (heq_of_eq (funext fun a => funext fun b => funext fun j => funext fun w => (H a b j w).1))
    (heq_of_eq (funext fun a => funext fun b => funext fun j => funext fun w => (H a b j w).2))

/-- Restriction in two steps is restriction along the composite. -/
theorem reindex_comp {l : ℕ} (φ : Fin (l + 1) →o Fin (m + 1)) :
    c.reindex (θ.comp φ) = (c.reindex θ).reindex φ := by
  have H : ∀ (a b : Fin (q + 1)) (j : Fin (l + 1))
      (w : (P.prod (cube j)).Points ((c.bundle a).unzip (θ (φ j))).dim),
      c.reindexIso (θ.comp φ) a b j w = (c.reindex θ).reindexIso φ a b j w ∧
        c.reindexIsoFrame (θ.comp φ) a b j w = (c.reindex θ).reindexIsoFrame φ a b j w :=
    fun a b j w => by
      have e := unzipPoint_comp θ φ j w
      by_cases hw : w ∈ (c.reindex θ).reindexSpace φ a j
      · have h₁ := c.reindexIso_of_mem (θ.comp φ) a b (w := w)
          ⟨(congrArg (· ∈ ((c.bundle a).unzip (θ (φ j))).space) e).mpr hw.1.1, hw.2⟩
        have h₂ := (c.reindex θ).reindexIso_of_mem φ a b hw
        have h₃ := c.reindexIso_of_mem θ a b hw.1
        exact ⟨(h₁.1.trans (congrArg (c.iso a b (θ (φ j))) e)).trans (h₂.1.trans h₃.1).symm,
          (h₁.2.trans (congrArg (c.isoFrame a b (θ (φ j))) e)).trans (h₂.2.trans h₃.2).symm⟩
      · have hw' : w ∉ c.reindexSpace (θ.comp φ) a j := fun h => hw
          ⟨⟨(congrArg (· ∈ ((c.bundle a).unzip (θ (φ j))).space) e).mp h.1,
            unzipMap_mem φ j h.2⟩, h.2⟩
        exact ⟨(indicator_of_notMem hw' _).trans (indicator_of_notMem hw _).symm,
          (indicator_of_notMem hw' _).trans (indicator_of_notMem hw _).symm⟩
  exact Chain.ext (funext fun a => (c.bundle a).reindex_comp θ φ)
    (heq_of_eq (funext fun a => funext fun b => funext fun j => funext fun w => (H a b j w).1))
    (heq_of_eq (funext fun a => funext fun b => funext fun j => funext fun w => (H a b j w).2))

end Chain

end ConstructibleBundle

end HigherFusion

end
