import Canon.AlgebraicTopology.Operad.RectilinearCubes
import Canon.AlgebraicTopology.Quasicategory.Operad.LittleCubes
import Canon.Lemmas.FoundationalLemmas.RectilinearCubes.MapsTo
import Mathlib.Topology.CompactOpen

/-!
# Morphisms of the little cubes category as rectilinear embeddings

`Operad.LittleCubesTensor.Hom k m n` records a morphism by corners of subcubes of `(0, 1)ᵏ`.
We prove that it is the space described by maps of the cube `□ᵏ = (-1, 1)ᵏ`: a map of pointed
sets `α` and, over every `j`, an open embedding of `□ᵏ × α⁻¹{j}` in `□ᵏ` that is rectilinear
on every component, with the compact-open topology; composition is composition of these maps,
and the active morphisms are the open embeddings of `□ᵏ × Fin m` in `□ᵏ × Fin n` that are
rectilinear on every component.
-/

noncomputable section

namespace FoundationalLemmas.LittleCubes

open Operad Topology

variable {k : ℕ}

/-- `f : □ᵏ × S → □ᵏ` is rectilinear on components: on `□ᵏ × {s}` it is `x ↦ a x + b`
with positive factors. -/
def IsRectilinear {S : Type*} (f : openCube k × S → openCube k) : Prop :=
  ∀ s, ∃ a b : Fin k → ℝ,
    (∀ i, 0 < a i) ∧ ∀ (x : openCube k) (i : Fin k), (f (x, s)).1 i = a i * x.1 i + b i

/-- The space of rectilinear open embeddings of `□ᵏ × S` in `□ᵏ`, as a space of maps. -/
abbrev Rect (k : ℕ) (S : Type*) [TopologicalSpace S] : Type _ :=
  {f : C(openCube k × S, openCube k) // IsOpenEmbedding f ∧ IsRectilinear f}

/-- An affine map of `□ᵏ` determines its coefficients. -/
theorem eq_of_eqOn_openCube (a b a' b' : Fin k → ℝ)
    (h : ∀ x ∈ openCube k, (fun i => a i * x i + b i) = fun i => a' i * x i + b' i) :
    a = a' ∧ b = b' := by
  have hc : ∀ t : ℝ, -1 < t → t < 1 → (fun _ => t) ∈ openCube k := fun t h1 h2 =>
    Set.mem_univ_pi.2 fun _ => ⟨h1, h2⟩
  have h0 := h _ (hc 0 (by norm_num) (by norm_num))
  have h1 := h _ (hc (1 / 2) (by norm_num) (by norm_num))
  exact ⟨funext fun i => by linarith [congrFun h0 i, congrFun h1 i],
    funext fun i => by linarith [congrFun h0 i]⟩

/-- The affine map of `ℝᵏ` in the coordinates of `(-1, 1)ᵏ` given by a little cube. -/
def affine (c : LittleCube k) (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i => (c.hi i - c.lo i) * x i + (c.hi i + c.lo i - 1)

/-- The affine map of a little cube sends `□ᵏ` into itself. -/
theorem affine_mem (c : LittleCube k) {x : Fin k → ℝ} (hx : x ∈ openCube k) :
    affine c x ∈ openCube k :=
  Set.mem_univ_pi.2 fun i =>
    (RectilinearCubes.mapsTo_Ioo_iff (sub_pos.2 (c.lo_lt_hi i))).2
      ⟨by linarith [c.zero_le_lo i], by linarith [c.hi_le_one i]⟩ _ (Set.mem_univ_pi.1 hx i)

/-- The rectilinear map `□ᵏ → □ᵏ` of a little cube. -/
def cubeMap (c : LittleCube k) : C(openCube k, openCube k) :=
  ⟨fun x => ⟨affine c x.1, affine_mem c x.2⟩,
    (continuous_pi fun i => (continuous_const.mul
      ((continuous_apply i).comp continuous_subtype_val)).add continuous_const).subtype_mk _⟩

/-- The coordinates of the map of a little cube. -/
theorem cubeMap_apply (c : LittleCube k) (x : openCube k) (i : Fin k) :
    (cubeMap c x).1 i = (c.hi i - c.lo i) * x.1 i + (c.hi i + c.lo i - 1) :=
  rfl

/-- The map of the unit cube is the identity. -/
theorem cubeMap_unit : cubeMap (LittleCube.unit : LittleCube k) = ContinuousMap.id _ :=
  ContinuousMap.ext fun x => Subtype.ext <| funext fun i => by
    simp [cubeMap_apply, LittleCube.unit]

/-- The map of a composite cube is the composite of the maps. -/
theorem cubeMap_comp (c d : LittleCube k) : cubeMap (c.comp d) = (cubeMap c).comp (cubeMap d) :=
  ContinuousMap.ext fun x => Subtype.ext <| funext fun i => by
    simp only [cubeMap_apply, LittleCube.comp, ContinuousMap.comp_apply]
    ring

/-- A little cube is determined by its map. -/
theorem cubeMap_injective : Function.Injective (cubeMap (k := k)) := by
  intro c d h
  obtain ⟨ha, hb⟩ := eq_of_eqOn_openCube (fun i => c.hi i - c.lo i)
    (fun i => c.hi i + c.lo i - 1) (fun i => d.hi i - d.lo i) (fun i => d.hi i + d.lo i - 1)
    fun x hx => (congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hx⟩) :)
  exact LittleCube.ext (funext fun i => by linarith [congrFun ha i, congrFun hb i])
    (funext fun i => by linarith [congrFun ha i, congrFun hb i])

/-- Every rectilinear map `□ᵏ → □ᵏ` is the map of a little cube. -/
theorem exists_cubeMap {f : openCube k → openCube k} {a b : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    (hf : ∀ x i, (f x).1 i = a i * x.1 i + b i) : ∃ c : LittleCube k, ∀ x, f x = cubeMap c x := by
  have hbd : ∀ i, -1 ≤ b i - a i ∧ b i + a i ≤ 1 := fun i => by
    refine (RectilinearCubes.mapsTo_Ioo_iff (ha i)).1 fun t ht => ?_
    have hx : Function.update (0 : Fin k → ℝ) i t ∈ openCube k :=
      Set.mem_univ_pi.2 fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simpa using ht
        · rw [Function.update_of_ne hj]; norm_num
    simpa [hf] using Set.mem_univ_pi.1 (f ⟨_, hx⟩).2 i
  exact ⟨⟨fun i => (b i - a i + 1) / 2, fun i => (b i + a i + 1) / 2,
    fun i => by linarith [(hbd i).1], fun i => by linarith [ha i],
    fun i => by linarith [(hbd i).2]⟩, fun x => Subtype.ext <| funext fun i => by
      simp only [hf, cubeMap_apply]; ring⟩

/-- The image of the map of a little cube is its open box, moved to `(-1, 1)ᵏ`. -/
theorem range_cubeMap (c : LittleCube k) :
    Set.range (cubeMap c) = {y : openCube k | (fun i => (y.1 i + 1) / 2) ∈ c.openBox} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine Set.mem_univ_pi.2 fun i => ?_
    have hx := Set.mem_univ_pi.1 x.2 i
    have hw := sub_pos.2 (c.lo_lt_hi i)
    simp only [cubeMap_apply, Set.mem_Ioo] at hx ⊢
    constructor <;> nlinarith [hx.1, hx.2]
  · intro hy
    refine ⟨⟨fun i => (y.1 i - (c.hi i + c.lo i - 1)) / (c.hi i - c.lo i),
      Set.mem_univ_pi.2 fun i => ?_⟩, Subtype.ext <| funext fun i => ?_⟩
    · have h := Set.mem_univ_pi.1 hy i
      simp only [Set.mem_Ioo] at h ⊢
      rw [lt_div_iff₀ (sub_pos.2 (c.lo_lt_hi i)), div_lt_iff₀ (sub_pos.2 (c.lo_lt_hi i))]
      constructor <;> linarith [h.1, h.2]
    · have := (sub_pos.2 (c.lo_lt_hi i)).ne'
      simp only [cubeMap_apply]
      field_simp
      ring

/-- Two little cubes have disjoint open boxes exactly when their maps have disjoint images. -/
theorem disjoint_range_cubeMap_iff (c d : LittleCube k) :
    Disjoint (Set.range (cubeMap c)) (Set.range (cubeMap d)) ↔ Disjoint c.openBox d.openBox := by
  rw [range_cubeMap, range_cubeMap, Set.disjoint_left, Set.disjoint_left]
  refine ⟨fun h x hc hd => ?_, fun h y hc hd => h hc hd⟩
  have hx : (fun i => 2 * x i - 1) ∈ openCube k := Set.mem_univ_pi.2 fun i => by
    have := Set.mem_univ_pi.1 hc i
    simp only [Set.mem_Ioo] at this ⊢
    constructor <;> linarith [this.1, this.2, c.zero_le_lo i, c.hi_le_one i]
  exact h (a := ⟨_, hx⟩) (by simpa using hc) (by simpa using hd)

/-- The open cube is open. -/
theorem isOpen_openCube (k : ℕ) : IsOpen (openCube k) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

/-- The map of a little cube is an open embedding. -/
theorem isOpenEmbedding_cubeMap (c : LittleCube k) : IsOpenEmbedding (cubeMap c) := by
  let e : (Fin k → ℝ) ≃ₜ (Fin k → ℝ) :=
    { toFun := affine c
      invFun := fun y i => (y i - (c.hi i + c.lo i - 1)) / (c.hi i - c.lo i)
      left_inv := fun x => funext fun i => by
        have := (sub_pos.2 (c.lo_lt_hi i)).ne'
        simp only [affine]; field_simp; ring
      right_inv := fun x => funext fun i => by
        have := (sub_pos.2 (c.lo_lt_hi i)).ne'
        simp only [affine]; field_simp; ring
      continuous_toFun := by unfold affine; fun_prop
      continuous_invFun := by fun_prop }
  refine IsOpenEmbedding.of_comp _ (isOpen_openCube k).isOpenEmbedding_subtypeVal ?_
  exact (show IsOpenEmbedding (fun x : openCube k => e x.1) from
    e.isOpenEmbedding.comp (isOpen_openCube k).isOpenEmbedding_subtypeVal)

section Rect

variable {S : Type*} [TopologicalSpace S] [DiscreteTopology S]

/-- The map `□ᵏ × S → □ᵏ` of a family of little cubes. -/
def famMap (c : S → LittleCube k) : C(openCube k × S, openCube k) :=
  ⟨fun p => cubeMap (c p.2) p.1, continuous_prod_of_discrete_right.2 fun s =>
      (cubeMap (c s)).continuous⟩

/-- A family of little cubes gives an open embedding exactly when its boxes are disjoint. -/
theorem isOpenEmbedding_famMap_iff (c : S → LittleCube k) :
    IsOpenEmbedding (famMap c) ↔ Pairwise fun s t => Disjoint (c s).openBox (c t).openBox := by
  constructor
  · intro h s t hst
    rw [← disjoint_range_cubeMap_iff, Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hst (congrArg Prod.snd (@h.injective (x, s) (y, t) hy.symm))
  · intro h
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (famMap c).continuous ?_ ?_
    · rintro ⟨x, s⟩ ⟨y, t⟩ hxy
      by_cases hst : s = t
      · subst hst
        exact Prod.ext ((isOpenEmbedding_cubeMap (c s)).injective hxy) rfl
      · exact (Set.disjoint_left.1 ((disjoint_range_cubeMap_iff _ _).2 (h hst))
          ⟨x, rfl⟩ ⟨y, hxy.symm⟩).elim
    · intro U hU
      rw [show famMap c '' U = ⋃ s, cubeMap (c s) '' ((fun x => (x, s)) ⁻¹' U) from ?_]
      · exact isOpen_iUnion fun s =>
          (isOpenEmbedding_cubeMap (c s)).isOpenMap _ (hU.preimage (by fun_prop))
      · ext y
        simp [famMap]
        tauto

/-- The map of a family of little cubes is rectilinear on components. -/
theorem isRectilinear_famMap (c : S → LittleCube k) : IsRectilinear (famMap c) := fun s =>
  ⟨fun i => (c s).hi i - (c s).lo i, fun i => (c s).hi i + (c s).lo i - 1,
    fun i => sub_pos.2 ((c s).lo_lt_hi i), fun _ _ => rfl⟩

/-- A family of little cubes is determined by its map. -/
theorem famMap_injective : Function.Injective (famMap (k := k) (S := S)) := fun _ _ h =>
  funext fun s => cubeMap_injective <| ContinuousMap.ext fun x => DFunLike.congr_fun h (x, s)

/-- Every rectilinear map is the map of a family of little cubes. -/
theorem exists_famMap {f : C(openCube k × S, openCube k)} (hf : IsRectilinear f) :
    ∃ c : S → LittleCube k, f = famMap c := by
  choose a b ha hab using hf
  choose c hc using fun s => exists_cubeMap (f := fun x => f (x, s)) (ha s) (hab s)
  exact ⟨c, ContinuousMap.ext fun p => hc p.2 p.1⟩

/-- The map of a family depends continuously on its corners, in the compact-open topology. -/
theorem continuous_famMap [Finite S] : Continuous (famMap (k := k) (S := S)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h0 : Continuous fun c : LittleCube k => (c.lo, c.hi) := continuous_induced_dom
  have hlo : Continuous fun c : LittleCube k => c.lo := continuous_fst.comp h0
  have hhi : Continuous fun c : LittleCube k => c.hi := continuous_snd.comp h0
  have h : Continuous fun p : LittleCube k × openCube k => cubeMap p.1 p.2 :=
    (continuous_pi fun i => (((continuous_apply i).comp (hhi.comp continuous_fst)).sub
      ((continuous_apply i).comp (hlo.comp continuous_fst))).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)) |>.add
      ((((continuous_apply i).comp (hhi.comp continuous_fst)).add
      ((continuous_apply i).comp (hlo.comp continuous_fst))).sub continuous_const)).subtype_mk _
  have hs : ∀ s : S, Continuous fun q : (S → LittleCube k) × openCube k => (q.1 s, q.2) :=
    fun s => ((continuous_apply s).comp continuous_fst).prodMk continuous_snd
  have h' : Continuous fun q : ((S → LittleCube k) × openCube k) × S =>
      cubeMap (q.1.1 q.2) q.1.2 :=
    continuous_prod_of_discrete_right.2 fun s => (h.comp (hs s) :)
  exact h'.comp (Homeomorph.prodAssoc _ _ _).symm.continuous

/-- The corners are recovered continuously from the map, so `famMap` is an embedding. -/
theorem isEmbedding_famMap [Finite S] : IsEmbedding (famMap (k := k) (S := S)) := by
  refine ⟨?_, famMap_injective⟩
  have hp : (fun _ => (1 / 2 : ℝ)) ∈ openCube k := Set.mem_univ_pi.2 fun _ => by norm_num
  have hm : (fun _ => (-1 / 2 : ℝ)) ∈ openCube k := Set.mem_univ_pi.2 fun _ => by norm_num
  let g : C(openCube k × S, openCube k) → S → (Fin k → ℝ) × (Fin k → ℝ) := fun f s =>
    (fun i => ((3 * (f (⟨_, hm⟩, s)).1 i - (f (⟨_, hp⟩, s)).1 i) / 2 + 1) / 2,
     fun i => ((3 * (f (⟨_, hp⟩, s)).1 i - (f (⟨_, hm⟩, s)).1 i) / 2 + 1) / 2)
  have hev : ∀ (p : openCube k × S) (i : Fin k),
      Continuous fun f : C(openCube k × S, openCube k) => (f p).1 i := fun p i =>
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_eval_const p))
  have hg : Continuous g := continuous_pi fun s => by
    refine .prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    · exact (((((hev (⟨_, hm⟩, s) i).const_mul 3).sub (hev (⟨_, hp⟩, s) i)).div_const 2).add
        continuous_const).div_const 2
    · exact (((((hev (⟨_, hp⟩, s) i).const_mul 3).sub (hev (⟨_, hm⟩, s) i)).div_const 2).add
        continuous_const).div_const 2
  refine IsInducing.of_comp continuous_famMap hg ?_
  rw [show g ∘ famMap = fun c s => ((c s).lo, (c s).hi) from ?_]
  · exact IsInducing.piMap fun _ : S => IsInducing.induced fun c : LittleCube k => (c.lo, c.hi)
  · funext c s
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp only [g, Function.comp_apply, famMap, ContinuousMap.coe_mk, cubeMap_apply] <;> ring

/-- `Rect(□ᵏ × S, □ᵏ)` is the space of families of little cubes with disjoint boxes. -/
def rectHomeomorph [Finite S] :
    {c : S → LittleCube k // Pairwise fun s t => Disjoint (c s).openBox (c t).openBox} ≃ₜ
      Rect k S := by
  have hE : IsEmbedding fun c : {c : S → LittleCube k //
      Pairwise fun s t => Disjoint (c s).openBox (c t).openBox} =>
      (⟨famMap c.1, (isOpenEmbedding_famMap_iff c.1).2 c.2, isRectilinear_famMap c.1⟩ :
        Rect k S) :=
    (isEmbedding_famMap.comp .subtypeVal).codRestrict
      {f : C(openCube k × S, openCube k) | IsOpenEmbedding f ∧ IsRectilinear f}
      fun c => ⟨(isOpenEmbedding_famMap_iff c.1).2 c.2, isRectilinear_famMap c.1⟩
  refine hE.toHomeomorphOfSurjective fun f => ?_
  obtain ⟨c, hc⟩ := exists_famMap f.2.2
  exact ⟨⟨c, (isOpenEmbedding_famMap_iff c).1 (hc ▸ f.2.1)⟩, Subtype.ext hc.symm⟩

end Rect

/-- The coefficient families of `rectilinearLittleCubes k` are the rectilinear embeddings of
`□ᵏ × Fin n` in `□ᵏ`. -/
theorem exists_rect_of_ops {n : ℕ} (c : (rectilinearLittleCubes k).ops n) :
    ∃ f : Rect k (Fin n), ∀ x s, (f.1 (x, s)).1 = rectilinearMap (c.1 s) x.1 := by
  obtain ⟨hpos, hmaps, hdisj⟩ := c.2
  choose d hd using fun s => exists_cubeMap
    (f := fun x : openCube k => (⟨_, hmaps s x.2⟩ : openCube k)) (a := (c.1 s).1) (b := (c.1 s).2)
    (hpos s) fun _ _ => rfl
  have hval : ∀ x s, (famMap d (x, s)).1 = rectilinearMap (c.1 s) x.1 := fun x s =>
    (congrArg Subtype.val (hd s x)).symm
  refine ⟨⟨famMap d, (isOpenEmbedding_famMap_iff d).2 fun s t hst => ?_,
    isRectilinear_famMap d⟩, hval⟩
  change Disjoint (d s).openBox (d t).openBox
  rw [← disjoint_range_cubeMap_iff, Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact Set.disjoint_left.1 (hdisj hst) ⟨x.1, x.2, rfl⟩
    ⟨y.1, y.2, (hval y t).symm.trans ((congrArg Subtype.val hy).trans (hval x s))⟩

/-- Every rectilinear embedding of `□ᵏ × Fin n` in `□ᵏ` comes from exactly one operation of
`rectilinearLittleCubes k`. -/
theorem existsUnique_ops_of_rect {n : ℕ} (f : Rect k (Fin n)) :
    ∃! c : (rectilinearLittleCubes k).ops n,
      ∀ x s, (f.1 (x, s)).1 = rectilinearMap (c.1 s) x.1 := by
  obtain ⟨d, hd⟩ := exists_famMap f.2.2
  have hdd := (isOpenEmbedding_famMap_iff d).1 (hd ▸ f.2.1)
  have hval : ∀ x s, (f.1 (x, s)).1 = affine (d s) x.1 := fun x s => by rw [hd]; rfl
  refine ⟨⟨fun s => (fun i => (d s).hi i - (d s).lo i, fun i => (d s).hi i + (d s).lo i - 1),
    fun s i => sub_pos.2 ((d s).lo_lt_hi i), fun s x hx => affine_mem (d s) hx,
    fun s t hst => ?_⟩, hval, fun c hc => ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact Set.disjoint_left.1 ((disjoint_range_cubeMap_iff _ _).2 (hdd hst))
      ⟨⟨x, hx⟩, rfl⟩ ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  · refine Subtype.ext (funext fun s => ?_)
    have h := eq_of_eqOn_openCube (c.1 s).1 (c.1 s).2 (fun i => (d s).hi i - (d s).lo i)
      (fun i => (d s).hi i + (d s).lo i - 1) fun x hx => (hc ⟨x, hx⟩ s).symm.trans (hval ⟨x, hx⟩ s)
    exact Prod.ext h.1 h.2

open Operad.LittleCubesTensor (Hom)

variable {l m n : ℕ}

/-- The map of pointed sets under a morphism. -/
def index (f : Hom k m n) (a : Fin m) : Option (Fin n) :=
  (f.1 a).map Prod.fst

/-- The cube of `a`; the unit cube if `a` goes to the base point. -/
def cube (f : Hom k m n) (a : Fin m) : LittleCube k :=
  (f.1 a).elim LittleCube.unit Prod.snd

/-- A morphism is given by its map of pointed sets and its cubes. -/
theorem eq_map_cube (f : Hom k m n) (a : Fin m) :
    f.1 a = (index f a).map fun j => (j, cube f a) := by
  unfold index cube
  rcases f.1 a with _ | p <;> rfl

/-- The value at an `a` over `j`. -/
theorem apply_eq_some (f : Hom k m n) {a : Fin m} {j : Fin n} (h : index f a = some j) :
    f.1 a = some (j, cube f a) := by
  rw [eq_map_cube f a, h]; rfl

/-- The cubes of a fibre have disjoint boxes. -/
theorem pairwise_cube (f : Hom k m n) (j : Fin n) :
    Pairwise fun a b : {a // index f a = some j} =>
      Disjoint (cube f a.1).openBox (cube f b.1).openBox := fun a b hab =>
  f.2 a.1 b.1 j _ _ (fun h => hab (Subtype.ext h)) (apply_eq_some f a.2) (apply_eq_some f b.2)

/-- The rectilinear embedding `□ᵏ × α⁻¹{j} → □ᵏ` of a morphism. -/
def toRect (f : Hom k m n) (j : Fin n) : Rect k {a // index f a = some j} :=
  ⟨famMap fun a => cube f a.1, (isOpenEmbedding_famMap_iff _).2 (pairwise_cube f j),
    isRectilinear_famMap _⟩

/-- The map of pointed sets of a composite is the composite. -/
theorem index_comp (f : Hom k l m) (g : Hom k m n) (a : Fin l) :
    index (f.comp g) a = (index f a).bind (index g) := by
  simp only [index, Hom.comp]
  rcases f.1 a with _ | ⟨i, c⟩
  · rfl
  · simp only [Option.bind_some, Option.map_some, index, Option.map_map]
    rfl

/-- The map of pointed sets of the identity is the identity. -/
theorem index_id (a : Fin n) : index (Hom.id k n) a = some a :=
  rfl

/-- The embeddings of the identity are identities. -/
theorem toRect_id (j : Fin n) (x : openCube k) (a : {a // index (Hom.id k n) a = some j}) :
    (toRect (Hom.id k n) j).1 (x, a) = x :=
  DFunLike.congr_fun cubeMap_unit x

/-- The embeddings of a composite are the composites of the embeddings. -/
theorem toRect_comp (f : Hom k l m) (g : Hom k m n) (x : openCube k) {a : Fin l} {i : Fin m}
    {j : Fin n} (hf : index f a = some i) (hg : index g i = some j) :
    (toRect (f.comp g) j).1 (x, ⟨a, by rw [index_comp, hf]; exact hg⟩) =
      (toRect g j).1 ((toRect f i).1 (x, ⟨a, hf⟩), ⟨i, hg⟩) := by
  have h : cube (f.comp g) a = (cube g i).comp (cube f a) := by
    change ((f.1 a).bind fun p => (g.1 p.1).map fun q => (q.1, q.2.comp p.2)).elim
      LittleCube.unit Prod.snd = _
    rw [apply_eq_some f hf, Option.bind_some, apply_eq_some g hg]
    rfl
  change cubeMap (cube (f.comp g) a) x = cubeMap (cube g i) (cubeMap (cube f a) x)
  rw [h, cubeMap_comp]
  rfl

/-- A map of pointed sets and rectilinear embeddings over every `j`. -/
abbrev Presentation (k m n : ℕ) : Type :=
  Σ α : Fin m → Option (Fin n), ∀ j, Rect k {a // α a = some j}

/-- The morphism with a given presentation. -/
def ofPresentation (p : Presentation k m n) : Hom k m n :=
  ⟨fun a => (p.1 a).pmap (fun j h => (j, (rectHomeomorph.symm (p.2 j)).1 ⟨a, h⟩)) fun _ h => h, by
    intro a b j c d hab ha hb
    simp only [Option.pmap_eq_some_iff] at ha hb
    obtain ⟨i, hi, -, hai⟩ := ha
    obtain ⟨i', hi', -, hbi⟩ := hb
    simp only [Prod.mk.injEq] at hai hbi
    obtain ⟨rfl, rfl⟩ := hai
    obtain ⟨rfl, rfl⟩ := hbi
    exact (rectHomeomorph.symm (p.2 j)).2 fun h => hab (congrArg Subtype.val h)⟩

/-- The value of a presented morphism at an `a` over `j`. -/
theorem ofPresentation_of_eq_some (p : Presentation k m n) {a : Fin m} {j : Fin n}
    (ha : p.1 a = some j) :
    (ofPresentation p).1 a = some (j, (rectHomeomorph.symm (p.2 j)).1 ⟨a, ha⟩) :=
  Option.pmap_some' (p := fun i => p.1 a = some i)
    (f := fun i h => (i, (rectHomeomorph.symm (p.2 i)).1 ⟨a, h⟩)) ha (h := fun _ h => h)

/-- The value of a presented morphism at an `a` over the base point. -/
theorem ofPresentation_of_eq_none (p : Presentation k m n) {a : Fin m} (ha : p.1 a = none) :
    (ofPresentation p).1 a = none :=
  Option.pmap_none' (p := fun i => p.1 a = some i)
    (f := fun i h => (i, (rectHomeomorph.symm (p.2 i)).1 ⟨a, h⟩)) ha (h := fun _ h => h)

/-- The map of pointed sets of a presented morphism. -/
theorem index_ofPresentation (p : Presentation k m n) : index (ofPresentation p) = p.1 := by
  funext a
  rcases h : p.1 a with _ | j
  · exact congrArg (Option.map Prod.fst) (ofPresentation_of_eq_none p h)
  · exact congrArg (Option.map Prod.fst) (ofPresentation_of_eq_some p h)

/-- The cube of a presented morphism at an `a` over `j`. -/
theorem cube_ofPresentation (p : Presentation k m n) (j : Fin n) (a : {a // p.1 a = some j}) :
    cube (ofPresentation p) a.1 = (rectHomeomorph.symm (p.2 j)).1 a := by
  obtain ⟨a, ha⟩ := a
  simp [cube, ofPresentation_of_eq_some p ha]

/-- A morphism is presented by its own embeddings. -/
theorem ofPresentation_toRect (f : Hom k m n) : ofPresentation ⟨index f, toRect f⟩ = f := by
  refine Subtype.ext (funext fun a => ?_)
  rw [eq_map_cube (ofPresentation _) a, index_ofPresentation, eq_map_cube f a]
  change Option.map _ (index f a) = _
  rcases h : index f a with _ | j
  · rfl
  · refine congrArg some (Prod.ext rfl ?_)
    refine (cube_ofPresentation ⟨index f, toRect f⟩ j ⟨a, h⟩).trans ?_
    exact congrFun (congrArg Subtype.val
      (rectHomeomorph.symm_apply_apply (⟨fun a => cube f a.1, pairwise_cube f j⟩ :
        {c : {a // index f a = some j} → LittleCube k //
          Pairwise fun s t => Disjoint (c s).openBox (c t).openBox}))) ⟨a, h⟩

/-- A presentation is determined by its morphism. -/
theorem ofPresentation_injective :
    Function.Injective (ofPresentation (k := k) (m := m) (n := n)) := by
  intro p q h
  obtain ⟨α, g⟩ := p
  obtain ⟨β, g'⟩ := q
  obtain rfl : α = β :=
    (index_ofPresentation ⟨α, g⟩).symm.trans ((congrArg index h).trans
        (index_ofPresentation ⟨β, g'⟩))
  refine congrArg (Sigma.mk α) (funext fun j => rectHomeomorph.symm.injective ?_)
  refine Subtype.ext (funext fun a => ?_)
  exact (cube_ofPresentation ⟨α, g⟩ j a).symm.trans
    ((congrArg (fun F => cube F a.1) h).trans (cube_ofPresentation ⟨α, g'⟩ j a))

/-- The map of pointed sets is locally constant. -/
theorem isOpen_index_eq (α : Fin m → Option (Fin n)) : IsOpen {f : Hom k m n | index f = α} := by
  have hφ : Continuous fun (f : Hom k m n) (a : Fin m) =>
      Equiv.optionEquivSumPUnit.{0} _ (f.1 a) := continuous_induced_dom
  have hF : Continuous fun (f : Hom k m n) (a : Fin m) =>
      Sum.map Prod.fst (id : PUnit.{1} → PUnit.{1})
        (Equiv.optionEquivSumPUnit.{0} _ (f.1 a)) :=
    continuous_pi fun a =>
      (continuous_fst.sumMap continuous_id).comp ((continuous_apply a).comp hφ)
  let t : Option (Fin n) → Fin n ⊕ PUnit.{1} := fun o => Equiv.optionEquivSumPUnit.{0} _ o
  have e : {f : Hom k m n | index f = α} = (fun (f : Hom k m n) (a : Fin m) =>
      Sum.map Prod.fst (id : PUnit.{1} → PUnit.{1})
        (Equiv.optionEquivSumPUnit.{0} _ (f.1 a))) ⁻¹' {fun a => t (α a)} := by
    ext f
    have hf : ∀ a, Sum.map Prod.fst (id : PUnit.{1} → PUnit.{1})
        (Equiv.optionEquivSumPUnit.{0} _ (f.1 a)) = t (index f a) := fun a => by
      simp only [index, t]
      rcases f.1 a with _ | p <;> rfl
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext hf]
    exact ⟨fun h => by rw [h], fun h => funext fun a => (Equiv.injective _) (congrFun h a)⟩
  rw [e]
  exact (isOpen_discrete _).preimage hF

/-- The cubes depend continuously on the morphism. -/
theorem continuous_cube : Continuous (cube : Hom k m n → Fin m → LittleCube k) := by
  have hφ : Continuous fun (f : Hom k m n) (a : Fin m) =>
      Equiv.optionEquivSumPUnit.{0} _ (f.1 a) := continuous_induced_dom
  refine continuous_pi fun a => ((continuous_snd.sumElim (continuous_const
    (y := (LittleCube.unit : LittleCube k)))).comp ((continuous_apply a).comp hφ)).congr fun f => ?_
  simp only [Function.comp_apply, cube]
  rcases f.1 a with _ | p <;> rfl

/-- A presented morphism depends continuously on the embeddings. -/
theorem continuous_ofPresentation :
    Continuous (ofPresentation (k := k) (m := m) (n := n)) := by
  refine continuous_sigma fun α => continuous_induced_rng.2 (continuous_pi fun a => ?_)
  rcases h : α a with _ | j
  · refine (continuous_const (y := Sum.inr PUnit.unit)).congr fun g => ?_
    change _ = Equiv.optionEquivSumPUnit.{0} _ ((ofPresentation ⟨α, g⟩).1 a)
    rw [ofPresentation_of_eq_none ⟨α, g⟩ h]
    rfl
  · refine (continuous_inl.comp ((continuous_const (y := j)).prodMk
      ((continuous_apply (⟨a, h⟩ : {a // α a = some j})).comp (continuous_subtype_val.comp
        (rectHomeomorph.symm.continuous.comp (continuous_apply j)))))).congr fun g => ?_
    change _ = Equiv.optionEquivSumPUnit.{0} _ ((ofPresentation ⟨α, g⟩).1 a)
    rw [ofPresentation_of_eq_some ⟨α, g⟩ h]
    rfl

/-- `ofPresentation` is an open map: on each summand it is inducing with open range. -/
theorem isOpenMap_ofPresentation : IsOpenMap (ofPresentation (k := k) (m := m) (n := n)) := by
  refine isOpenMap_sigma.2 fun α => ?_
  let ψ : (Fin m → LittleCube k) → ∀ j : Fin n,
      C(openCube k × {a // α a = some j}, openCube k) := fun c j => famMap fun a => c a.1
  have hψ : Continuous ψ := continuous_pi fun j =>
    continuous_famMap.comp (continuous_pi fun a => continuous_apply a.1)
  have hc : Continuous fun g => ofPresentation (⟨α, g⟩ : Presentation k m n) :=
    continuous_ofPresentation.comp continuous_sigmaMk
  have hind : IsInducing fun g => ofPresentation (⟨α, g⟩ : Presentation k m n) := by
    refine IsInducing.of_comp hc (hψ.comp continuous_cube) ?_
    rw [show (ψ ∘ cube) ∘ (fun g => ofPresentation (⟨α, g⟩ : Presentation k m n)) =
      fun g j => (g j).1 from ?_]
    · exact IsInducing.piMap fun j => IsInducing.subtypeVal
    · funext g j
      refine (congrArg famMap (funext fun a => cube_ofPresentation ⟨α, g⟩ j a)).trans ?_
      exact congrArg Subtype.val (rectHomeomorph.apply_symm_apply (g j))
  refine hind.isOpenMap ?_
  convert isOpen_index_eq (k := k) α
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact index_ofPresentation ⟨α, g⟩
  · rintro rfl
    exact ⟨toRect f, ofPresentation_toRect f⟩

/-- `Hom(⟨m⟩, ⟨n⟩)` is, as a space, the disjoint union over the maps of pointed sets of the
products of the spaces of rectilinear embeddings. -/
def presentationHomeomorph : Presentation k m n ≃ₜ Hom k m n :=
  (Equiv.ofBijective _ ⟨ofPresentation_injective,
    fun f => ⟨⟨index f, toRect f⟩, ofPresentation_toRect f⟩⟩).toHomeomorphOfContinuousOpen
      continuous_ofPresentation isOpenMap_ofPresentation

/-- Under the homeomorphism a morphism has the presentation by its embeddings. -/
theorem presentationHomeomorph_symm_apply (f : Hom k m n) :
    presentationHomeomorph.symm f = ⟨index f, toRect f⟩ :=
  presentationHomeomorph.injective <|
    (presentationHomeomorph.apply_symm_apply f).trans (ofPresentation_toRect f).symm

/-- The active morphisms are the open embeddings of `□ᵏ × Fin m` in `□ᵏ × Fin n` that are
rectilinear on each component: every active morphism gives one, whose component index is the
map of pointed sets, and every one comes from exactly one active morphism. -/
theorem existsUnique_of_isOpenEmbedding (F : C(openCube k × Fin m, openCube k × Fin n))
    (hF : IsOpenEmbedding F) (α : Fin m → Fin n) (hα : ∀ x a, (F (x, a)).2 = α a)
    (hr : IsRectilinear fun p => (F p).1) :
    ∃! f : Hom k m n, ∃ hf : ∀ a, index f a = some (α a),
      ∀ x a, F (x, a) = ((toRect f (α a)).1 (x, ⟨a, hf a⟩), α a) := by
  obtain ⟨c, hc⟩ := exists_famMap (f := ⟨fun p => (F p).1, by fun_prop⟩) hr
  have hFc : ∀ x a, F (x, a) = (cubeMap (c a) x, α a) := fun x a =>
    Prod.ext (DFunLike.congr_fun hc (x, a)) (hα x a)
  refine ⟨⟨fun a => some (α a, c a), ?_⟩, ⟨fun _ => rfl, hFc⟩, ?_⟩
  · intro a b j d d' hab ha hb
    simp only [Option.some.injEq, Prod.mk.injEq] at ha hb
    obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨hj, rfl⟩ := hb
    rw [← disjoint_range_cubeMap_iff, Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hab (congrArg Prod.snd (@hF.injective (x, a) (y, b) (by rw [hFc, hFc, hy, hj])))
  · rintro g ⟨hg, hgF⟩
    refine Subtype.ext (funext fun a => (apply_eq_some g (hg a)).trans ?_)
    refine congrArg some (Prod.ext rfl (cubeMap_injective (ContinuousMap.ext fun x => ?_)))
    exact congrArg Prod.fst ((hgF x a).symm.trans (hFc x a))

/-- An active morphism gives an open embedding `□ᵏ × Fin m → □ᵏ × Fin n`, rectilinear on each
component. -/
theorem exists_isOpenEmbedding_of_active {f : Hom k m n}
    (hf : LittleCubesTensor.activeMorphisms k (X := m) (Y := n) f) :
    ∃ (α : Fin m → Fin n) (hα : ∀ a, index f a = some (α a))
      (F : C(openCube k × Fin m, openCube k × Fin n)), IsOpenEmbedding F ∧
        IsRectilinear (fun p => (F p).1) ∧
        ∀ x a, F (x, a) = ((toRect f (α a)).1 (x, ⟨a, hα a⟩), α a) := by
  have hne : ∀ a, f.1 a ≠ none := hf
  have hs : ∀ a, ∃ j, index f a = some j := fun a =>
    Option.ne_none_iff_exists'.1 (by simpa [index] using hne a)
  choose α hα using hs
  have hcont : Continuous fun p : openCube k × Fin m => ((famMap (cube f)) p, α p.2) := by fun_prop
  refine ⟨α, hα, ⟨_, hcont⟩, IsOpenEmbedding.of_continuous_injective_isOpenMap hcont ?_ ?_,
    isRectilinear_famMap _, fun x a => rfl⟩
  · rintro ⟨x, a⟩ ⟨y, b⟩ h
    obtain ⟨hxy, hab⟩ := Prod.mk.inj h
    have h' := @(toRect f (α b)).2.1.injective (x, ⟨a, (hα a).trans (congrArg some hab)⟩)
      (y, ⟨b, hα b⟩) hxy
    obtain ⟨hx, ha⟩ := Prod.mk.inj h'
    exact Prod.ext hx (congrArg Subtype.val ha)
  · intro U hU
    change IsOpen ((fun p : openCube k × Fin m => ((famMap (cube f)) p, α p.2)) '' U)
    rw [show (fun p : openCube k × Fin m => ((famMap (cube f)) p, α p.2)) '' U =
      ⋃ a, (cubeMap (cube f a) '' ((fun x => (x, a)) ⁻¹' U)) ×ˢ ({α a} : Set (Fin n)) from ?_]
    · exact isOpen_iUnion fun a => ((isOpenEmbedding_cubeMap _).isOpenMap _
        (hU.preimage (by fun_prop))).prod (isOpen_discrete _)
    · ext ⟨y, j⟩
      simp [famMap]
      tauto

/-- Any two cubes with disjoint interiors, abutting ones included, are the cubes of a morphism
`⟨2⟩ → ⟨1⟩`: the embeddings of different cubes need disjoint images, not disjoint closures. -/
theorem exists_hom_of_disjoint (c d : LittleCube k) (h : Disjoint c.openBox d.openBox) :
    ∃ f : Hom k 2 1, f.1 0 = some (0, c) ∧ f.1 1 = some (0, d) := by
  refine ⟨⟨![some (0, c), some (0, d)], ?_⟩, rfl, rfl⟩
  intro a b j c' d' hab ha hb
  fin_cases a <;> fin_cases b <;> simp_all
  exact h.symm

end FoundationalLemmas.LittleCubes
