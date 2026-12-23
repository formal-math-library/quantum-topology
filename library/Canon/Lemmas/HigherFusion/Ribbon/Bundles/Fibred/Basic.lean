import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Operators

/-!
# Constructible bundles in products with given fibres

Let `D j` be a family of framed manifolds with walls for every vertex `j` of the simplex.  Among the
constructible bundles with the fibres `D j` over the vertices are those whose unzips are open parts
of the products of the `D j` with the cubes, and all of them over the strata.

## Main definitions

* `HigherFusion.FibredBundle D`: these bundles.
* `HigherFusion.FibredBundle.toConstructible`: the constructible bundle.
* `HigherFusion.FibredBundle.pull`, `HigherFusion.FibredBundle.reindex`: the operators on the
  parameters and on the simplex.
-/

open Set Filter
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth isSmooth_fst)
open Region (face lower unzipMap unzipMap_mem unzipMap_mem_Ioc unzipMap_mem_face lower_unzipMap
  isSmooth_unzipMap lower_mem_face)
open ConstructibleBundle (isSmooth_pullParam isSmooth_unzipParam unzipPoint unzipPoint_id
  unzipPoint_comp unzipPoint_lower)

variable {P Q : ParameterSpace} {m n : ℕ}

/-- The part with the points `S` of the product of a family of manifolds with a cube. -/
abbrev FramedFamily.part (W : FramedFamily P) {j : ℕ} (S : Set ((P.prod (cube j)).Points W.dim)) :
    FramedFamily (P.prod (cube j)) :=
  (W.pull Prod.fst).inter S

/-- The points over the unit cube of the product of a family of manifolds with a cube. -/
def FramedFamily.cubeSpace (W : FramedFamily P) (j : ℕ) : Set ((P.prod (cube j)).Points W.dim) :=
  {x | (x.1, x.2.1) ∈ W.space ∧ x.2 ∈ overCube P j}

/-- Framed maps of equal families, in the same spaces. -/
theorem FramedFamily.IsFramedMap.congr {N N' : ℕ} {S S₁ T T₁ : Set (P.Points N)}
    {S' S'₁ T' T'₁ : Set (Q.Points N')} {A A₁ : P.Points N → Matrix (Fin 3) (Fin N) ℝ}
    {A' A'₁ : Q.Points N' → Matrix (Fin 3) (Fin N') ℝ} {ρ : P.Point → Q.Point} {C : Set P.Point}
    {f f₁ : P.Points N → Fin N' → ℝ} {F F₁ : P.Points N → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
    (H : IsFramedMap ⟨N, S, T, A⟩ ⟨N', S', T', A'⟩ ρ C f F)
    (h : (⟨N, S, T, A⟩ : FramedFamily P) = ⟨N, S₁, T₁, A₁⟩)
    (h' : (⟨N', S', T', A'⟩ : FramedFamily Q) = ⟨N', S'₁, T'₁, A'₁⟩) (hf : f = f₁) (hF : F = F₁) :
    IsFramedMap ⟨N, S₁, T₁, A₁⟩ ⟨N', S'₁, T'₁, A'₁⟩ ρ C f₁ F₁ := by
  obtain ⟨-, rfl, rfl, rfl⟩ := FramedFamily.mk.inj h
  obtain ⟨-, rfl, rfl, rfl⟩ := FramedFamily.mk.inj h'
  exact hf ▸ hF ▸ H

/-- Open parts of the product with a cube are families of manifolds with walls. -/
theorem FramedFamily.IsManifold.part {W : FramedFamily P} (hW : W.IsManifold univ) {j : ℕ}
    {S : Set ((P.prod (cube j)).Points W.dim)} (hS : ∃ O, IsOpen O ∧ S = O ∩ W.cubeSpace j) :
    (W.part S).IsManifold (overCube P j) := by
  obtain ⟨O, hO, h⟩ := hS
  have H := (hW.pull (isSmooth_fst (Q := cube j))).inter (C := overCube P j) (S := S)
    fun w hw => by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (h.le hw.2).1), self_mem_nhdsWithin]
        with z hz hz'
      exact ⟨fun hz => (h.le hz).2.2, fun hz'' => h.ge ⟨hz, hz', hz''⟩⟩
  rwa [preimage_univ, univ_inter] at H

/-- The constructible bundles over the `n`-simplex whose unzips are open parts of the products of
the given families `D j` with the cubes, and all of them over the strata. -/
@[ext]
structure FibredBundle (D : Fin (n + 1) → FramedFamily P) where
  /-- The points of the unzips. -/
  U : ∀ j : Fin (n + 1), Set ((P.prod (cube j)).Points (D j).dim)
  /-- The link maps, for `i ≤ j`. -/
  link : ∀ i j : Fin (n + 1), i ≤ j → (P.prod (cube j)).Points (D j).dim → Fin (D i).dim → ℝ
  /-- Their homotopies of frames. -/
  frame : ∀ i j : Fin (n + 1), i ≤ j → (P.prod (cube j)).Points (D j).dim → unitInterval →
    Matrix (Fin 3) (Fin 3) ℝ
  exists_isOpen : ∀ j : Fin (n + 1), ∃ O, IsOpen O ∧ U j = O ∩ (D j).cubeSpace j
  generic : ∀ (j : Fin (n + 1)) (x : (P.prod (cube j)).Points (D j).dim),
    (x.1, x.2.1) ∈ (D j).space → x.2 ∈ overStratum P j → x ∈ U j
  isFramedMap : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ((D j).part (U j)).IsFramedMap
    ((D i).part (U i)) (Prod.map id (lower h)) {b | b.2 ∈ face i j} (link i j h) (frame i j h)
  refl : ∀ j, ∀ x ∈ U j, link j j le_rfl x = x.1 ∧ ∀ t, frame j j le_rfl x t = 1
  trans : ∀ (i j k : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ k), ∀ x ∈ U k, x.2.2 ∈ face i k →
    x.2.2 ∈ face j k → link i j h (link j k h' x, x.2.1, lower h' x.2.2) = link i k (h.trans h') x ∧
      ∀ t, frame i j h (link j k h' x, x.2.1, lower h' x.2.2) t * frame j k h' x t =
        frame i k (h.trans h') x t

namespace FibredBundle

variable {D : Fin (n + 1) → FramedFamily P} (b : FibredBundle D)

/-- The points of the unzips lie in the products. -/
theorem mem_cubeSpace {j : Fin (n + 1)} {x : (P.prod (cube j)).Points (D j).dim} (hx : x ∈ b.U j) :
    x ∈ (D j).cubeSpace j :=
  have ⟨_, _, h⟩ := b.exists_isOpen j
  (h.le hx).2

/-- The walls of the unzips lie in them. -/
theorem wall_subset (j : Fin (n + 1)) : ((D j).part (b.U j)).wall ⊆ ((D j).part (b.U j)).space :=
  fun _ hx => ⟨(b.mem_cubeSpace hx.2).1, hx.2⟩

/-- The link maps lead to the unzips. -/
theorem link_mem {i j : Fin (n + 1)} (h : i ≤ j) {x : (P.prod (cube j)).Points (D j).dim}
    (hx : x ∈ b.U j) (hi : x.2.2 ∈ face i j) :
    (b.link i j h x, x.2.1, lower h x.2.2) ∈ b.U i :=
  ((b.isFramedMap i j h).mapsTo x ⟨(b.mem_cubeSpace hx).1, hx⟩ hi).2

/-- The unzips are families of manifolds with walls. -/
theorem isManifold (hD : ∀ j, (D j).IsManifold univ) (j : Fin (n + 1)) :
    ((D j).part (b.U j)).IsManifold (overCube P j) :=
  (hD j).part (b.exists_isOpen j)

/-- The constructible bundle. -/
abbrev toConstructible (hD : ∀ j, (D j).IsManifold univ) (hD' : ∀ j, (D j).IsFibreBundle univ) :
    ConstructibleBundle P n where
  unzip j := (D j).part (b.U j)
  link := b.link
  frame := b.frame
  isManifold := b.isManifold hD
  isFibreBundle j := ((hD' j).pull (isSmooth_fst (Q := cube j))).inter (subset_univ _)
    (b.generic j)
  isFramedMap := b.isFramedMap
  refl j x hx := b.refl j x hx.2
  trans i j k h h' x hx := b.trans i j k h h' x hx.2

variable {b} in
/-- Bundles with the same points and the same link maps and homotopies of frames on them are
equal. -/
theorem ext_of_mem {b' : FibredBundle D} (hU : ∀ j x, x ∈ b.U j ↔ x ∈ b'.U j)
    (h : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ x ∈ b.U j, x.2.2 ∈ face i j →
      b.link i j h x = b'.link i j h x ∧ b.frame i j h x = b'.frame i j h x) : b = b' := by
  have H : ∀ i j h x, b.link i j h x = b'.link i j h x ∧ b.frame i j h x = b'.frame i j h x := by
    intro i j hij x
    by_cases hx : x ∈ b.U j ∧ x.2.2 ∈ face i j
    · exact h i j hij x hx.1 hx.2
    · have h₁ := (b.isFramedMap i j hij).eq_zero x fun k => hx ⟨k.1.2, k.2⟩
      have h₂ := (b'.isFramedMap i j hij).eq_zero x fun k => hx ⟨(hU j x).2 k.1.2, k.2⟩
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  exact FibredBundle.ext (funext fun j => Set.ext (hU j))
    (funext fun i => funext fun j => funext fun h => funext fun x => (H i j h x).1)
    (funext fun i => funext fun j => funext fun h => funext fun x => (H i j h x).2)

/-- The family of bundles over the parameters `Q` given by one over `P`. -/
def pull (g : Q.Point → P.Point) (hg : IsSmooth g) : FibredBundle fun j => (D j).pull g where
  U j := {x | (x.1, g x.2.1, x.2.2) ∈ b.U j}
  link i j h x := b.link i j h (x.1, g x.2.1, x.2.2)
  frame i j h x := b.frame i j h (x.1, g x.2.1, x.2.2)
  exists_isOpen j := by
    obtain ⟨O, hO, h⟩ := b.exists_isOpen j
    have hc : Continuous fun x : (Q.prod (cube j)).Points (D j).dim => (x.1, g x.2.1, x.2.2) := by
      have := hg.continuous
      fun_prop
    exact ⟨_, hO.preimage hc, Set.ext fun x => Set.ext_iff.1 h (x.1, g x.2.1, x.2.2)⟩
  generic j x hx hu := b.generic j _ hx hu
  isFramedMap i j h := by
    have H := (b.isFramedMap i j h).pull (R := Q.prod (cube j)) (R' := Q.prod (cube i))
      (q' := Prod.map g id) (σ := Prod.map id (lower h)) (isSmooth_pullParam hg j) (fun _ _ => rfl)
      (b.wall_subset j)
    exact H
  refl j _ hx := b.refl j _ hx
  trans i j k h h' _ hx := b.trans i j k h h' _ hx

variable (θ : Fin (m + 1) →o Fin (n + 1))

/-- The points of the restriction along an operator. -/
def reindexSet (j : Fin (m + 1)) : Set ((P.prod (cube j)).Points (D (θ j)).dim) :=
  {x | x.2 ∈ overCube P j} ∩ {x | unzipPoint θ j x ∈ b.U (θ j)}

/-- The link maps of the restriction. -/
def reindexLink (i j : Fin (m + 1)) (h : i ≤ j) :
    (P.prod (cube j)).Points (D (θ j)).dim → Fin (D (θ i)).dim → ℝ :=
  (b.reindexSet θ j ∩ {x | x.2.2 ∈ face i j}).indicator fun x =>
    b.link (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x)

/-- Their homotopies of frames. -/
def reindexFrame (i j : Fin (m + 1)) (h : i ≤ j) :
    (P.prod (cube j)).Points (D (θ j)).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  (b.reindexSet θ j ∩ {x | x.2.2 ∈ face i j}).indicator fun x =>
    b.frame (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x)

/-- The link maps of the restriction on the faces. -/
theorem reindex_of_mem {i j : Fin (m + 1)} (h : i ≤ j) {x : (P.prod (cube j)).Points (D (θ j)).dim}
    (hx : x ∈ b.reindexSet θ j) (hi : x.2.2 ∈ face i j) :
    b.reindexLink θ i j h x = b.link (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x) ∧
      b.reindexFrame θ i j h x = b.frame (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x) :=
  have hx' : x ∈ b.reindexSet θ j ∩ {x | x.2.2 ∈ face i j} := ⟨hx, hi⟩
  ⟨indicator_of_mem hx' fun x => b.link (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x),
    indicator_of_mem hx' fun x => b.frame (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x)⟩

/-- The unzips of the restriction. -/
theorem part_reindexSet (j : Fin (m + 1)) : (D (θ j)).part (b.reindexSet θ j) =
    (((D (θ j)).part (b.U (θ j))).pull (Prod.map id (unzipMap θ j))).inter
      {x | x.2 ∈ overCube P j} := by
  refine FramedFamily.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_)
  · exact Set.ext fun x => ⟨fun hx => ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩, fun hx => ⟨hx.1.1, hx.2, hx.1.2⟩⟩
  · exact Set.ext fun x => ⟨fun hx => ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩, fun hx => ⟨hx.1.1, hx.2, hx.1.2⟩⟩
  · exact (indicator_indicator _ _ _).symm

/-- The points of the restriction over a face. -/
theorem inter_reindexSet (i j : Fin (m + 1)) : {x : (P.prod (cube j)).Points (D (θ j)).dim |
    unzipPoint θ j x ∈ ((D (θ j)).part (b.U (θ j))).space ∧ x.2.2 ∈ face i j} =
      b.reindexSet θ j ∩ {x | x.2.2 ∈ face i j} :=
  Set.ext fun _ => ⟨fun hx => ⟨⟨hx.2.1, hx.1.2⟩, hx.2⟩,
    fun hx => ⟨⟨(b.mem_cubeSpace hx.1.2).1, hx.1.2⟩, hx.2⟩⟩

/-- The restriction along an operator of the simplex. -/
def reindex : FibredBundle (D ∘ θ) where
  U := b.reindexSet θ
  link := b.reindexLink θ
  frame := b.reindexFrame θ
  exists_isOpen j := by
    obtain ⟨O, hO, h⟩ := b.exists_isOpen (θ j)
    refine ⟨_, hO.preimage (f := unzipPoint θ j) (continuous_fst.prodMk
      ((isSmooth_unzipParam θ j).continuous.comp' continuous_snd)), Set.ext fun x => ⟨fun hx => ?_,
        fun hx => ⟨hx.2.2, h.ge ⟨hx.1, hx.2.1, unzipMap_mem θ j hx.2.2⟩⟩⟩⟩
    exact ⟨(h.le hx.2).1, (h.le hx.2).2.1, hx.1⟩
  generic j x hx hu := ⟨fun k => Ioc_subset_Icc_self (hu k),
    b.generic (θ j) _ hx (unzipMap_mem_Ioc θ j hu)⟩
  isFramedMap i j h := by
    have H := (b.isFramedMap (θ i) (θ j) (θ.monotone h)).pullOver
      (R := P.prod (cube j)) (R' := P.prod (cube i)) (g' := Prod.map id (unzipMap θ i))
      (σ := Prod.map id (lower h)) (D := overCube P j) (D' := overCube P i)
      (E := {b | b.2 ∈ face i j}) (isSmooth_unzipParam θ j)
      (fun b hb => ⟨unzipMap_mem_face θ h hb, Prod.ext rfl (lower_unzipMap θ h b.2).symm⟩)
      (fun _ hb => hb.1) (fun _ hb => (lower_mem_face h hb).1) (b.wall_subset (θ j))
      (b.wall_subset (θ i))
    have e := b.inter_reindexSet θ i j
    exact H.congr (b.part_reindexSet θ j).symm (b.part_reindexSet θ i).symm
      (congrArg (Set.indicator · _) e) (congrArg (Set.indicator · _) e)
  refl j x hx := by
    have h := b.reindex_of_mem θ le_rfl hx ⟨hx.1, fun h => absurd h (lt_irrefl _)⟩
    rw [h.1, h.2]
    exact b.refl (θ j) _ hx.2
  trans i j k h h' x hx hi hj := by
    have hl := b.link_mem (θ.monotone h') hx.2 (unzipMap_mem_face θ h' hj)
    have h₁ := b.reindex_of_mem θ h' hx hj
    have h₂ := b.reindex_of_mem θ (h.trans h') hx hi
    have h₃ := b.reindex_of_mem θ h
      (x := (b.reindexLink θ j k h' x, x.2.1, lower h' x.2.2)) ⟨(lower_mem_face h' hj).1, by
        rw [h₁.1, mem_ofPred_eq, unzipPoint_lower]
        exact hl⟩ (lower_mem_face h' hi)
    rw [h₃.1, h₃.2, h₁.1, h₁.2, h₂.1, h₂.2, unzipPoint_lower]
    exact b.trans _ _ _ (θ.monotone h) (θ.monotone h') _ hx.2 (unzipMap_mem_face θ (h.trans h') hi)
      (unzipMap_mem_face θ h' hj)

/-- Restriction along the identity changes nothing. -/
theorem reindex_id : b.reindex OrderHom.id = b := by
  have e := fun (j : Fin (n + 1)) x => unzipPoint_id (P := P) j (N := (D j).dim) x
  refine ext_of_mem (b := b.reindex OrderHom.id) (b' := b) (fun j x => ?_) fun i j h x hx hi => ?_
  · exact ⟨fun h => (congrArg (· ∈ b.U j) (e j x)).mp h.2,
      fun h => ⟨(b.mem_cubeSpace h).2, (congrArg (· ∈ b.U j) (e j x)).mpr h⟩⟩
  · have H := b.reindex_of_mem OrderHom.id h hx hi
    exact ⟨H.1.trans (congrArg (b.link i j h) (e j x)),
      H.2.trans (congrArg (b.frame i j h) (e j x))⟩

/-- Restriction in two steps is restriction along the composite. -/
theorem reindex_comp {l : ℕ} (φ : Fin (l + 1) →o Fin (m + 1)) :
    b.reindex (θ.comp φ) = (b.reindex θ).reindex φ := by
  have e := fun j x => unzipPoint_comp (P := P) θ φ j (N := (D (θ (φ j))).dim) x
  have hU : ∀ j x, x ∈ b.reindexSet (θ.comp φ) j ↔ x ∈ (b.reindex θ).reindexSet φ j := fun j x =>
    and_congr_right fun hx => (iff_of_eq (congrArg (· ∈ b.U (θ (φ j))) (e j x))).trans
      (and_iff_right (unzipMap_mem φ j hx)).symm
  refine ext_of_mem (b' := (b.reindex θ).reindex φ) hU fun i j h x hx hi => ?_
  have hx' := (hU j x).1 hx
  have h₁ := b.reindex_of_mem (θ.comp φ) h hx hi
  have h₂ := (b.reindex θ).reindex_of_mem φ h hx' hi
  have h₃ := b.reindex_of_mem θ (φ.monotone h) hx'.2 (unzipMap_mem_face φ h hi)
  exact ⟨(h₁.1.trans (congrArg (b.link (θ (φ i)) (θ (φ j)) _) (e j x))).trans
    (h₂.1.trans h₃.1).symm, (h₁.2.trans (congrArg (b.frame (θ (φ i)) (θ (φ j)) _) (e j x))).trans
      (h₂.2.trans h₃.2).symm⟩

/-- The two kinds of operators commute. -/
theorem pull_reindex (g : Q.Point → P.Point) (hg : IsSmooth g) :
    (b.reindex θ).pull g hg = (b.pull g hg).reindex θ :=
  rfl

section

variable (hD : ∀ j, (D j).IsManifold univ) (hD' : ∀ j, (D j).IsFibreBundle univ)

/-- The constructible bundle of a restriction. -/
theorem toConstructible_reindex :
    (b.reindex θ).toConstructible (fun j => hD (θ j)) (fun j => hD' (θ j)) =
      (b.toConstructible hD hD').reindex θ :=
  ConstructibleBundle.ext (funext (b.part_reindexSet θ))
    (heq_of_eq (funext fun i => funext fun j => funext fun h => congrArg (Set.indicator · fun x =>
      b.link (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x)) (b.inter_reindexSet θ i j).symm))
    (heq_of_eq (funext fun i => funext fun j => funext fun h => congrArg (Set.indicator · fun x =>
      b.frame (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x)) (b.inter_reindexSet θ i j).symm))

/-- The constructible bundle of a family over other parameters. -/
theorem toConstructible_pull (g : Q.Point → P.Point) (hg : IsSmooth g) :
    (b.pull g hg).toConstructible (fun j => (hD j).pull hg) (fun j => (hD' j).pull hg) =
      (b.toConstructible hD hD').pull g hg :=
  rfl

end

end FibredBundle

end HigherFusion

end
