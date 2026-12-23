import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.MapSlide
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Transport

/-!
# Slides of isomorphisms of bundles with given fibres

A slide `κ` moves the coordinates `u` of the cubes over the strata towards the vertices: what an
isomorphism of bundles with given fibres did at the point `u` it does after the slide at the point
`(1 - κ) u + κ`.  Its source stays.  After the slide `0` the isomorphism is the same.

## Main definitions

* `HigherFusion.FibredBundle.slide`, `HigherFusion.FibredBundle.slideIso`: the slide of an
  isomorphism.
-/

open CategoryTheory Set Filter
open scoped Topology

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (Progress toVertex toVertex_pos isSmooth_toVertex)
open ConstructibleBundle (Hom)

variable {P : ParameterSpace} {n : ℕ}

namespace FramedFamily

variable {W W' : FramedFamily P} {κ : Progress P} {j : ℕ}
  {S T : Set ((P.prod (cube j)).Points W.dim)} {S' T' : Set ((P.prod (cube j)).Points W'.dim)}

/-- Slides keep the unit cube. -/
theorem toVertex_mem_overCube (κ : Progress P) {s : (P.prod (cube j)).Point}
    (hs : s ∈ overCube P j) : toVertex κ.time s ∈ overCube P j :=
  Region.toVertex_mem (fun s => (κ.mem s).1) (fun s => (κ.mem s).2) hs

/-- The parts of the product with a cube after a slide. -/
theorem part_slide (hT : ∀ x ∈ T, (x.1, toVertex κ.time x.2) ∈ S) :
    ((W.part S).pull (toVertex κ.time)).inter T = W.part T := by
  refine FramedFamily.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_)
  · exact Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hT x hx.2⟩, hx.2⟩⟩
  · exact Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hT x hx.2⟩, hx.2⟩⟩
  · exact indicator_congr fun x hx => indicator_of_mem (hT x hx) (W.pull Prod.fst).frame

/-- Open parts of products with cubes are open. -/
theorem eventually_part (hT : ∃ O, IsOpen O ∧ T = O ∩ W.cubeSpace j)
    (hS : ∀ x ∈ S, (x.1, x.2.1) ∈ W.space) {x : (P.prod (cube j)).Points W.dim} (hx : x ∈ T) :
    ∀ᶠ z in 𝓝[S] x, z ∈ T ↔ z.2 ∈ overCube P j := by
  obtain ⟨O, hO, h⟩ := hT
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (h.le hx).1), self_mem_nhdsWithin]
    with z hz hz'
  exact ⟨fun hz => (h.le hz).2.2, fun hz'' => h.ge ⟨hz, hS z hz', hz''⟩⟩

/-- Framed maps of open parts of products with cubes after a slide. -/
theorem isFramedMap_slide {f : (P.prod (cube j)).Points W.dim → Fin W'.dim → ℝ}
    {F : (P.prod (cube j)).Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
    (hf : (W.part S).IsFramedMap (W'.part S') id (overCube P j) f F)
    (hW : W.wall ⊆ W.space) (hW' : W'.wall ⊆ W'.space)
    (hT : ∃ O, IsOpen O ∧ T = O ∩ W.cubeSpace j) (hT' : ∃ O, IsOpen O ∧ T' = O ∩ W'.cubeSpace j)
    (hS : ∀ x ∈ T, (x.1, toVertex κ.time x.2) ∈ S)
    (hS' : ∀ x ∈ T', (x.1, toVertex κ.time x.2) ∈ S')
    (h : ∀ x : (P.prod (cube j)).Points W.dim, (x.1, toVertex κ.time x.2) ∈ S →
      (x ∈ T ↔ (f (x.1, toVertex κ.time x.2), x.2) ∈ T')) :
    (W.part T).IsFramedMap (W'.part T') id (overCube P j)
      (T.indicator fun x => f (x.1, toVertex κ.time x.2))
      (T.indicator fun x => F (x.1, toVertex κ.time x.2)) := by
  have h₂ := hf.pull (R := P.prod (cube j)) (R' := P.prod (cube j)) (q' := toVertex κ.time)
    (σ := id) (isSmooth_toVertex κ.isSmooth j) (fun _ _ => rfl) fun x hx => ⟨hW hx.1, hx.2⟩
  have h₃ := (h₂.inter (fun x hx => eventually_part hT (fun z hz => hz.1) hx.2)
    (fun x hx => eventually_part hT' (fun z hz => hz.1) hx.2) (fun x hx _ => h x hx.2)
    (fun x hx => ⟨hW hx.1, hx.2⟩) fun x hx => ⟨hW' hx.1, hx.2⟩).mono (D := overCube P j)
      (fun _ => toVertex_mem_overCube κ) fun x hx => ⟨⟨hW hx.1.1, hx.1.2⟩, hx.2⟩
  have h₄ : {x ∈ (((W.part S).pull (toVertex κ.time)).inter T).space | x.2 ∈ overCube P j} ∩ T =
      T := by
    obtain ⟨O, _, h⟩ := hT
    exact inter_eq_right.2 fun x hx => ⟨⟨⟨(h.le hx).2.1, hS x hx⟩, hx⟩, (h.le hx).2.2⟩
  rw [indicator_indicator, indicator_indicator, h₄] at h₃
  exact h₃.congr (part_slide hS) (part_slide hS') rfl rfl

end FramedFamily

namespace FibredBundle

variable {D : Fin (n + 1) → FramedFamily P} {b b' : FibredBundle D}
  {hD : ∀ j, (D j).IsManifold univ} {hD' : ∀ j, (D j).IsFibreBundle univ}
  (e : b.toConstructible hD hD' ≅ b'.toConstructible hD hD')

/-- Isomorphisms lead to the unzips. -/
theorem hom_mem {j : Fin (n + 1)} {x : (P.prod (cube j)).Points (D j).dim} (hx : x ∈ b.U j) :
    (Hom.map e.hom j x, x.2) ∈ b'.U j :=
  (Hom.map_mem e.hom ⟨(b.mem_cubeSpace hx).1, hx⟩).2

/-- An isomorphism and its inverse. -/
theorem inv_hom {j : Fin (n + 1)} {x : (P.prod (cube j)).Points (D j).dim} (hx : x ∈ b.U j) :
    Hom.map e.inv j (Hom.map e.hom j x, x.2) = x.1 ∧
      ∀ t, Hom.mapFrame e.inv j (Hom.map e.hom j x, x.2) t * Hom.mapFrame e.hom j x t = 1 := by
  have hx' : x ∈ ((b.toConstructible hD hD').unzip j).space := ⟨(b.mem_cubeSpace hx).1, hx⟩
  have h := Hom.comp_eq_iff.1 e.hom_inv_id j x hx'
  have h' := Hom.eq_id_iff.1 (Eq.refl (𝟙 (b.toConstructible hD hD'))) j x hx'
  exact ⟨h.1.trans h'.1, fun t => (h.2 t).trans (h'.2 t)⟩

/-- Isomorphisms are onto. -/
theorem exists_hom_eq {j : Fin (n + 1)} {x : (P.prod (cube j)).Points (D j).dim} (hx : x ∈ b'.U j) :
    ∃ y ∈ b.U j, (Hom.map e.hom j y, y.2) = x :=
  ⟨_, hom_mem e.symm hx, Prod.ext (inv_hom e.symm hx).1 rfl⟩

/-- An isomorphism from a bundle is given, with its target, by its values on the unzips. -/
theorem sigma_eq {b'' : FibredBundle D} {e : b.toConstructible hD hD' ≅ b'.toConstructible hD hD'}
    {e' : b.toConstructible hD hD' ≅ b''.toConstructible hD hD'}
    (h : ∀ j, ∀ x ∈ b.U j, Hom.map e.hom j x = Hom.map e'.hom j x ∧
      ∀ t, Hom.mapFrame e.hom j x t = Hom.mapFrame e'.hom j x t) :
    (⟨b', e⟩ : Σ y : FibredBundle D, b.toConstructible hD hD' ≅ y.toConstructible hD hD') =
      ⟨b'', e'⟩ := by
  obtain rfl : b' = b'' := by
    refine ext_of_mem (fun j x => ⟨fun hx => ?_, fun hx => ?_⟩) fun i j hij x hx hi => ?_
    · obtain ⟨y, hy, rfl⟩ := exists_hom_eq e hx
      exact (h j y hy).1.symm ▸ hom_mem e' hy
    · obtain ⟨y, hy, rfl⟩ := exists_hom_eq e' hx
      exact (h j y hy).1 ▸ hom_mem e hy
    · obtain ⟨y, hy, rfl⟩ := exists_hom_eq e hx
      have h₁ := Hom.link e.hom i j hij y ⟨(b.mem_cubeSpace hy).1, hy⟩ hi
      have h₂ := Hom.link e'.hom i j hij y ⟨(b.mem_cubeSpace hy).1, hy⟩ hi
      have hz := h i _ (b.link_mem hij hy hi)
      rw [← (h j y hy).1] at h₂
      refine ⟨h₁.1.trans (hz.1.trans h₂.1.symm), funext fun t => ?_⟩
      have h₃ := (h₁.2 t).trans ((congrArg (· * _) (hz.2 t)).trans (h₂.2 t).symm)
      rw [← (h j y hy).2] at h₃
      exact (IsUnit.of_mul_eq_one_right _ ((inv_hom e hy).2 t)).mul_left_inj.1 h₃
  exact congrArg (Sigma.mk _) (Iso.ext (Hom.ext_of_mem fun j x hx => h j x hx.2))

/-- The points of the unzips of the second bundle after the slide `κ`. -/
def slideSet (κ : Progress P) (j : Fin (n + 1)) : Set ((P.prod (cube j)).Points (D j).dim) :=
  {x | (x.1, toVertex κ.time x.2) ∈ b'.U j ∧
    (Hom.map e.inv j (x.1, toVertex κ.time x.2), x.2) ∈ b.U j}

variable (κ : Progress P)

/-- The unzips after the slide are open in the products of the fibres with the cubes. -/
theorem exists_isOpen_slideSet (j : Fin (n + 1)) :
    ∃ O, IsOpen O ∧ slideSet e κ j = O ∩ (D j).cubeSpace j := by
  obtain ⟨O, hO, hU⟩ := b'.exists_isOpen j
  obtain ⟨O', hO', hU'⟩ := b.exists_isOpen j
  have hτ : Continuous fun x : (P.prod (cube j)).Points (D j).dim => (x.1, toVertex κ.time x.2) :=
    continuous_fst.prodMk ((isSmooth_toVertex κ.isSmooth j).continuous.comp' continuous_snd)
  have hf : ContinuousOn (fun x : (P.prod (cube j)).Points (D j).dim =>
      (Hom.map e.inv j (x.1, toVertex κ.time x.2), x.2))
      {x | (x.1, toVertex κ.time x.2) ∈ b'.U j} :=
    ((Hom.isFramedMap e.inv j).continuousOn_map.comp hτ.continuousOn
      fun x (hx : (x.1, toVertex κ.time x.2) ∈ b'.U j) =>
        have h := b'.mem_cubeSpace hx
        ⟨⟨h.1, hx⟩, h.2⟩).prodMk continuous_snd.continuousOn
  obtain ⟨V, hV, h⟩ := continuousOn_iff'.1 hf O' hO'
  refine ⟨V ∩ (fun x => (x.1, toVertex κ.time x.2)) ⁻¹' O, hV.inter (hO.preimage hτ), ?_⟩
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact ⟨⟨(h.le ⟨(hU'.le hx.2).1, hx.1⟩).1, (hU.le hx.1).1⟩, (hU.le hx.1).2.1, (hU'.le hx.2).2.2⟩
  · have hx' : (x.1, toVertex κ.time x.2) ∈ b'.U j :=
      hU.ge ⟨hx.1.2, hx.2.1, FramedFamily.toVertex_mem_overCube κ hx.2.2⟩
    exact ⟨hx', hU'.ge ⟨(h.ge ⟨hx.1.1, hx'⟩).1, (b.mem_cubeSpace (hom_mem e.symm hx')).1, hx.2.2⟩⟩

/-- The unzips after the slide contain everything over the strata. -/
theorem mem_slideSet (j : Fin (n + 1)) (x : (P.prod (cube j)).Points (D j).dim)
    (hx : (x.1, x.2.1) ∈ (D j).space) (hu : x.2 ∈ overStratum P j) : x ∈ slideSet e κ j := by
  have h := b'.generic j (x.1, toVertex κ.time x.2) hx (toVertex_pos (fun s => (κ.mem s).1)
    (fun s => (κ.mem s).2) (fun k => Ioc_subset_Icc_self (hu k)) fun _ k => (hu k).1)
  exact ⟨h, b.generic j _ (b.mem_cubeSpace (hom_mem e.symm h)).1 hu⟩

/-- The isomorphism carries the unzips to those after the slide. -/
theorem mem_slideSet_iff {j : Fin (n + 1)} {x : (P.prod (cube j)).Points (D j).dim}
    (hx : (x.1, toVertex κ.time x.2) ∈ b.U j) :
    x ∈ b.U j ↔ (Hom.map e.hom j (x.1, toVertex κ.time x.2), x.2) ∈ slideSet e κ j :=
  ((and_iff_right (hom_mem e hx)).trans
    (iff_of_eq (congrArg (fun y => (y, x.2) ∈ b.U j) (inv_hom e hx).1))).symm

/-- The isomorphisms of the unzips after the slide. -/
def slideUnzip (j : Fin (n + 1)) :
    ((D j).part (b.U j)).Iso ((D j).part (slideSet e κ j)) (overCube P j) where
  hom := (b.U j).indicator fun x => Hom.map e.hom j (x.1, toVertex κ.time x.2)
  homFrame := (b.U j).indicator fun x => Hom.mapFrame e.hom j (x.1, toVertex κ.time x.2)
  inv := (slideSet e κ j).indicator fun x => Hom.map e.inv j (x.1, toVertex κ.time x.2)
  invFrame := (slideSet e κ j).indicator fun x => Hom.mapFrame e.inv j (x.1, toVertex κ.time x.2)
  isFramedMap_hom := FramedFamily.isFramedMap_slide (Hom.isFramedMap e.hom j)
    (hD j).subset (hD j).subset (b.exists_isOpen j) (exists_isOpen_slideSet e κ j)
      (fun _ => b.toVertex_mem κ) (fun _ hx => hx.1) fun _ => mem_slideSet_iff e κ
  isFramedMap_inv := FramedFamily.isFramedMap_slide (Hom.isFramedMap e.inv j)
    (hD j).subset (hD j).subset (exists_isOpen_slideSet e κ j) (b.exists_isOpen j)
      (fun _ hx => hx.1) (fun _ => b.toVertex_mem κ) fun x hx => and_iff_right hx
  hom_inv x hx _ := by
    have hx' := b.toVertex_mem κ hx.2
    have h := (mem_slideSet_iff e κ hx').1 hx.2
    simp only [indicator_of_mem hx.2, indicator_of_mem h]
    exact inv_hom e hx'
  inv_hom x hx _ := by
    simp only [indicator_of_mem hx.2, indicator_of_mem hx.2.2]
    exact inv_hom e.symm hx.2.1

/-- The second bundle after the slide `κ`. -/
def slide : FibredBundle D :=
  transport (b.toConstructible hD hD') hD (exists_isOpen_slideSet e κ)
    (mem_slideSet e κ) (slideUnzip e κ)

/-- **The slide of an isomorphism**: what the isomorphism did at the point `u` of a cube it now does
at the point `(1 - κ) u + κ`. -/
def slideIso : b.toConstructible hD hD' ≅ (slide e κ).toConstructible hD hD' :=
  transportIso _ hD _ _ _ hD'

/-- The values of the slide of an isomorphism. -/
theorem slideIso_of_mem {j : Fin (n + 1)} {x : (P.prod (cube j)).Points (D j).dim}
    (hx : x ∈ b.U j) :
    Hom.map (slideIso e κ).hom j x = Hom.map e.hom j (x.1, toVertex κ.time x.2) ∧
      ∀ t, Hom.mapFrame (slideIso e κ).hom j x t =
        Hom.mapFrame e.hom j (x.1, toVertex κ.time x.2) t :=
  ⟨indicator_of_mem hx fun x => Hom.map e.hom j (x.1, toVertex κ.time x.2),
    congrFun (indicator_of_mem hx fun x => Hom.mapFrame e.hom j (x.1, toVertex κ.time x.2))⟩

/-- The slide `0` changes nothing. -/
theorem slide_of_eq_zero (h : ∀ s, κ.time s = 0) :
    (⟨slide e κ, slideIso e κ⟩ :
      Σ y : FibredBundle D, b.toConstructible hD hD' ≅ y.toConstructible hD hD') = ⟨b', e⟩ :=
  sigma_eq fun j x hx => by
    have hx' : (x.1, toVertex κ.time x.2) = x :=
      Prod.ext rfl (Prod.ext rfl (funext fun k => by simp [toVertex, h]))
    rw [(slideIso_of_mem e κ hx).1, hx']
    exact ⟨rfl, fun t => by rw [(slideIso_of_mem e κ hx).2, hx']⟩

end FibredBundle

end HigherFusion

end
