import Canon.AlgebraicTopology.Quasicategory.Operad.LittleCubes
import Canon.Lemmas.InfinityCat.LittleCubesOperad

/-!
# The two topological categories of operators of little cubes

A rectilinear embedding of `(-1, 1)^k` in itself is the same as a little cube in `[0, 1]^k`, given
by its corners.  The rewriting is a homeomorphism, so the morphisms of `InfinityCat.CubeFam k`,
whose coherent nerve is `InfinityCat.LittleCubesOperad k`, and those of
`Operad.LittleCubesTensor k` form homeomorphic spaces, compatibly with identities, composition and
the maps of pointed sets.

## Main declarations

* `FoundationalLemmas.LittleCubes.cornerHomeo`: rectilinear embeddings are little cubes.
* `FoundationalLemmas.LittleCubes.homHomeo`: the spaces of morphisms agree.
* `FoundationalLemmas.LittleCubes.homHomeo_comp`: composites correspond.
-/

open InfinityCat

noncomputable section

namespace FoundationalLemmas.LittleCubes

variable {k : ℕ}

/-- The little cube in `[0, 1]^k` of a rectilinear embedding `x ↦ a x + b` of `(-1, 1)^k`: its
corners are `(b - a + 1) / 2` and `(b + a + 1) / 2`. -/
def toCorner (c : RectEmb k) : Operad.LittleCube k where
  lo i := (c.shift i - c.scale i + 1) / 2
  hi i := (c.shift i + c.scale i + 1) / 2
  zero_le_lo i := by linarith [c.shift_bounds i]
  lo_lt_hi i := by linarith [c.scale_pos i]
  hi_le_one i := by linarith [c.shift_bounds i]

/-- The rectilinear embedding of `(-1, 1)^k` in itself of a little cube in `[0, 1]^k`. -/
def ofCorner (d : Operad.LittleCube k) : RectEmb k :=
  RectEmb.ofCoeff (fun i => d.hi i - d.lo i) (fun i => d.hi i + d.lo i - 1)
    (fun i => sub_pos.2 (d.lo_lt_hi i))
    (fun i => ⟨by linarith [d.zero_le_lo i], by linarith [d.hi_le_one i]⟩)

/-- Reading a rectilinear embedding off the corners of its cube gives it back. -/
theorem ofCorner_toCorner (c : RectEmb k) : ofCorner (toCorner c) = c :=
  RectEmb.ext
    (funext fun i => show (c.shift i + c.scale i + 1) / 2 - (c.shift i - c.scale i + 1) / 2 =
      c.scale i by ring)
    (funext fun i => show (c.shift i + c.scale i + 1) / 2 + (c.shift i - c.scale i + 1) / 2 - 1 =
      c.shift i by ring)

/-- The corners of the cube of the embedding of a little cube are the corners of that cube. -/
theorem toCorner_ofCorner (d : Operad.LittleCube k) : toCorner (ofCorner d) = d :=
  Operad.LittleCube.ext
    (funext fun i => show (d.hi i + d.lo i - 1 - (d.hi i - d.lo i) + 1) / 2 = d.lo i by ring)
    (funext fun i => show (d.hi i + d.lo i - 1 + (d.hi i - d.lo i) + 1) / 2 = d.hi i by ring)

/-- Rectilinear embeddings of `(-1, 1)^k` in itself, topologised by their coefficients, are
homeomorphic to little cubes in `[0, 1]^k`, topologised by their corners. -/
def cornerHomeo (k : ℕ) : RectEmb k ≃ₜ Operad.LittleCube k where
  toFun := toCorner
  invFun := ofCorner
  left_inv := ofCorner_toCorner
  right_inv := toCorner_ofCorner
  continuous_toFun := by
    have hs : Continuous fun c : RectEmb k => c.scale :=
      continuous_fst.comp continuous_subtype_val
    have hb : Continuous fun c : RectEmb k => c.shift :=
      continuous_snd.comp continuous_subtype_val
    refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_) <;>
      refine continuous_pi fun i => ?_
    · exact (((continuous_apply i).comp hb).sub ((continuous_apply i).comp hs) |>.add
        continuous_const).div_const 2
    · exact (((continuous_apply i).comp hb).add ((continuous_apply i).comp hs) |>.add
        continuous_const).div_const 2
  continuous_invFun := by
    have h : Continuous fun d : Operad.LittleCube k => (d.lo, d.hi) := continuous_induced_dom
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _ <;>
      refine continuous_pi fun i => ?_
    · exact ((continuous_apply i).comp (continuous_snd.comp h)).sub
        ((continuous_apply i).comp (continuous_fst.comp h))
    · exact (((continuous_apply i).comp (continuous_snd.comp h)).add
        ((continuous_apply i).comp (continuous_fst.comp h))).sub continuous_const

/-- The identity of the cube is the unit cube. -/
theorem toCorner_id : toCorner (RectEmb.id k) = Operad.LittleCube.unit :=
  Operad.LittleCube.ext
    (funext fun _ => show ((0 : ℝ) - 1 + 1) / 2 = 0 by norm_num)
    (funext fun _ => show ((0 : ℝ) + 1 + 1) / 2 = 1 by norm_num)

/-- A composite of rectilinear embeddings is a composite of little cubes. -/
theorem toCorner_comp (c' c : RectEmb k) :
    toCorner (c'.comp c) = (toCorner c').comp (toCorner c) := by
  ext i <;> simp only [toCorner, Operad.LittleCube.comp, RectEmb.comp, RectEmb.scale,
    RectEmb.shift] <;> ring

/-- Two rectilinear embeddings have disjoint images exactly when the open boxes of their little
cubes are disjoint. -/
theorem disjoint_openBox_toCorner (c c' : RectEmb k) :
    Disjoint (toCorner c).openBox (toCorner c').openBox ↔ Disjoint c.image c'.image := by
  have key : ∀ (c : RectEmb k) (y : Fin k → ℝ),
      y ∈ c.image ↔ (fun i => (y i + 1) / 2) ∈ (toCorner c).openBox := by
    intro c y
    rw [RectEmb.image_eq]
    simp only [toCorner, Operad.LittleCube.openBox, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_Ioo]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [Set.disjoint_left, Set.disjoint_left]
  refine ⟨fun h y hy hy' => h ((key c y).1 hy) ((key c' y).1 hy'), fun h x hx hx' => ?_⟩
  have e : x = fun i => ((2 * x i - 1) + 1) / 2 := funext fun i => by ring
  rw [e] at hx hx'
  exact h ((key c _).2 hx) ((key c' _).2 hx')

/-- What a morphism does to one cube, with the cube given by its corners. -/
def slotEquiv (k n : ℕ) : CubeFam.Slot k n ≃ Option (Fin n × Operad.LittleCube k) where
  toFun := Sum.elim (fun _ => none) fun s => some (s.1, toCorner s.2)
  invFun o := o.elim (Sum.inl PUnit.unit) fun p => Sum.inr ⟨p.1, ofCorner p.2⟩
  left_inv := by
    rintro (⟨⟩ | ⟨j, c⟩)
    · rfl
    · exact congrArg (fun e => Sum.inr (Sigma.mk j e)) (ofCorner_toCorner c)
  right_inv := by
    rintro (_ | ⟨j, d⟩)
    · rfl
    · exact congrArg (fun e => some (j, e)) (toCorner_ofCorner d)

/-- A slot is `some (j, d)` in corners exactly when it embeds in the cube `j` by the embedding of
`d`. -/
theorem slotEquiv_eq_some {n : ℕ} {s : CubeFam.Slot k n} {j : Fin n} {d : Operad.LittleCube k} :
    slotEquiv k n s = some (j, d) ↔ s = Sum.inr ⟨j, ofCorner d⟩ :=
  ⟨fun h => ((slotEquiv k n).symm_apply_apply s).symm.trans (by rw [h]; rfl),
    fun h => h ▸ (slotEquiv k n).apply_symm_apply (some (j, d))⟩

/-- A family of slots is disjoint exactly when its little cubes over one index have disjoint open
boxes. -/
theorem isDisjoint_iff {m n : ℕ} (f : Fin m → CubeFam.Slot k n) :
    CubeFam.Slot.IsDisjoint f ↔ ∀ a b j c d, a ≠ b → slotEquiv k n (f a) = some (j, c) →
      slotEquiv k n (f b) = some (j, d) → Disjoint c.openBox d.openBox := by
  constructor
  · intro h a b j c d hab ha hb
    have := h a b j _ _ hab (slotEquiv_eq_some.1 ha) (slotEquiv_eq_some.1 hb)
    rwa [← disjoint_openBox_toCorner, toCorner_ofCorner, toCorner_ofCorner] at this
  · intro h a b j c d hab ha hb
    rw [← disjoint_openBox_toCorner]
    exact h a b j _ _ hab (slotEquiv_eq_some.2 (by rw [ofCorner_toCorner]; exact ha))
      (slotEquiv_eq_some.2 (by rw [ofCorner_toCorner]; exact hb))

/-- The slots of a morphism, topologised as in `Operad.LittleCubesTensor`, are homeomorphic to
those of `CubeFam`. -/
def slotHomeo (k n : ℕ) : CubeFam.Slot k n ≃ₜ (Fin n × Operad.LittleCube k) ⊕ PUnit.{1} where
  toEquiv := (slotEquiv k n).trans (Equiv.optionEquivSumPUnit _)
  continuous_toFun := by
    refine continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun j => ?_⟩
    exact continuous_inl.comp (continuous_const.prodMk (cornerHomeo k).continuous)
  continuous_invFun := by
    refine continuous_sum_dom.2 ⟨?_, continuous_const⟩
    exact continuous_prod_of_discrete_left.2 fun j =>
      continuous_inr.comp (continuous_sigmaMk.comp (cornerHomeo k).symm.continuous)

/-- The space of morphisms `⟨m⟩ → ⟨n⟩` of `CubeFam k` is homeomorphic to that of
`Operad.LittleCubesTensor k`, by rewriting each cube by its corners. -/
def homHomeo (k m n : ℕ) : CubeFam.Hom k m n ≃ₜ Operad.LittleCubesTensor.Hom k m n where
  toFun f := ⟨fun a => slotEquiv k n (f.1 a), (isDisjoint_iff f.1).1 f.2⟩
  invFun g := ⟨fun a => (slotEquiv k n).symm (g.1 a), (isDisjoint_iff _).2 <| by
    simpa only [Equiv.apply_symm_apply] using g.2⟩
  left_inv f := Subtype.ext (funext fun a => (slotEquiv k n).symm_apply_apply (f.1 a))
  right_inv g := Subtype.ext (funext fun a => (slotEquiv k n).apply_symm_apply (g.1 a))
  continuous_toFun := continuous_induced_rng.2 <| continuous_pi fun a =>
    (slotHomeo k n).continuous.comp ((continuous_apply a).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    have h : Continuous fun (g : Operad.LittleCubesTensor.Hom k m n) =>
        Equiv.optionEquivSumPUnit.{0} _ (g.1 a) :=
      (continuous_apply a).comp (continuous_induced_dom (f := fun (g :
        Operad.LittleCubesTensor.Hom k m n) a => Equiv.optionEquivSumPUnit.{0} _ (g.1 a)))
    refine ((slotHomeo k n).symm.continuous.comp h).congr fun g => ?_
    exact congrArg (slotEquiv k n).symm ((Equiv.optionEquivSumPUnit _).symm_apply_apply (g.1 a))

/-- The rewriting by corners sends identities to identities. -/
theorem homHomeo_id (k n : ℕ) :
    homHomeo k n n (CubeFam.Hom.id k n) = Operad.LittleCubesTensor.Hom.id k n :=
  Subtype.ext (funext fun a => congrArg (fun e => some (a, e)) toCorner_id)

/-- The rewriting by corners sends composites to composites. -/
theorem homHomeo_comp {l m n : ℕ} (f : CubeFam.Hom k l m) (g : CubeFam.Hom k m n) :
    homHomeo k l n (f.comp g) = (homHomeo k l m f).comp (homHomeo k m n g) := by
  refine Subtype.ext (funext fun a => ?_)
  change slotEquiv k n (CubeFam.Slot.comp g.1 (f.1 a)) =
    (slotEquiv k m (f.1 a)).bind fun p =>
      (slotEquiv k n (g.1 p.1)).map fun q => (q.1, q.2.comp p.2)
  rcases f.1 a with _ | ⟨i, c⟩
  · rfl
  change slotEquiv k n (Sum.map _ _ (g.1 i)) = (slotEquiv k n (g.1 i)).map _
  rcases g.1 i with _ | ⟨j, d⟩
  · rfl
  exact congrArg (fun e => some (j, e)) (toCorner_comp d c)

/-- The rewriting by corners keeps the map of pointed sets under a morphism. -/
theorem homHomeo_index {m n : ℕ} (f : CubeFam.Hom k m n) (a : Fin m) :
    ((homHomeo k m n f).1 a).map Prod.fst = f.index a := by
  change (slotEquiv k n (f.1 a)).map Prod.fst = (f.1 a).index
  rcases f.1 a with _ | ⟨i, c⟩ <;> rfl

/-- The rewriting from corners back to rectilinear embeddings sends identities to identities. -/
theorem homHomeo_symm_id (k n : ℕ) :
    (homHomeo k n n).symm (Operad.LittleCubesTensor.Hom.id k n) = CubeFam.Hom.id k n :=
  (homHomeo k n n).symm_apply_eq.2 (homHomeo_id k n).symm

/-- The rewriting from corners back to rectilinear embeddings sends composites to composites. -/
theorem homHomeo_symm_comp {l m n : ℕ} (f : Operad.LittleCubesTensor.Hom k l m)
    (g : Operad.LittleCubesTensor.Hom k m n) :
    (homHomeo k l n).symm (f.comp g) =
      CubeFam.Hom.comp ((homHomeo k l m).symm f) ((homHomeo k m n).symm g) :=
  (homHomeo k l n).symm_apply_eq.2
    ((congrArg₂ Operad.LittleCubesTensor.Hom.comp ((homHomeo k l m).apply_symm_apply f).symm
      ((homHomeo k m n).apply_symm_apply g).symm).trans (homHomeo_comp _ _).symm)

end FoundationalLemmas.LittleCubes
