import Canon.Lemmas.FoundationalLemmas.LittleCubes.Rectilinear

/-!
# Morphisms to one point and isomorphisms in the category of little cubes

The active morphisms `⟨m⟩ → ⟨1⟩` form the space of `m`-ary operations of the little cubes operad,
and the isomorphisms are the bijections of indices with identity cubes.

## Main results

* `exists_isEmbedding_ops`: the link with `Operad.littleCubes`.
* `isIso_iff_exists_equiv`: the isomorphisms.
-/

noncomputable section

namespace FoundationalLemmas.LittleCubes

open CategoryTheory Operad Operad.LittleCubesTensor Topology

variable {k m : ℕ}

/-- The operations of the little cubes operad embed in the morphisms to one point, as the active
ones. -/
theorem exists_isEmbedding_ops (k m : ℕ) :
    ∃ e : (littleCubes k).ops m → Hom k m 1, IsEmbedding e ∧
      (∀ c a, (e c).1 a = some (0, c.1 a)) ∧
      ∀ f, f ∈ Set.range e ↔ activeMorphisms k (X := (m : ℕ)) (Y := (1 : ℕ)) f := by
  let e : (littleCubes k).ops m → Hom k m 1 := fun c =>
    ⟨fun a => some (0, c.1 a), fun a b j x y hab ha hb => by
      obtain rfl := (congrArg Prod.snd (Option.some.inj ha))
      obtain rfl := (congrArg Prod.snd (Option.some.inj hb))
      exact c.2 hab⟩
  refine ⟨e, ?_, fun _ _ => rfl, fun f => ⟨?_, fun h => ?_⟩⟩
  · refine .of_comp (g := fun f : Hom k m 1 => cube f) (continuous_induced_rng.2
      (continuous_pi fun a => continuous_inl.comp (continuous_const.prodMk
        ((continuous_apply a).comp continuous_subtype_val)))) continuous_cube ?_
    exact IsEmbedding.subtypeVal (p := fun c : Fin m → LittleCube k =>
      Pairwise fun r s ↦ Disjoint (c r).openBox (c s).openBox)
  · rintro ⟨c, rfl⟩ a
    exact Option.some_ne_none _
  · have hsome : ∀ a, ∃ c, f.1 a = some (0, c) := fun a => by
      obtain ⟨⟨j, c⟩, hc⟩ := Option.ne_none_iff_exists'.1 (h a)
      exact ⟨c, hc.trans (by rw [Subsingleton.elim j 0])⟩
    choose c hc using hsome
    exact ⟨⟨c, fun a b hab => f.2 a b 0 _ _ hab (hc a) (hc b)⟩,
      Subtype.ext (funext fun a => (hc a).symm)⟩

/-- Two little cubes compose to the identity only if both are the identity. -/
theorem eq_unit_of_comp_eq_unit {c d : LittleCube k} (h : c.comp d = LittleCube.unit) :
    c = LittleCube.unit ∧ d = LittleCube.unit := by
  have key : ∀ i, c.lo i = 0 ∧ c.hi i = 1 ∧ d.lo i = 0 ∧ d.hi i = 1 := fun i => by
    have hlo : (c.hi i - c.lo i) * d.lo i + c.lo i = 0 := congrFun (congrArg LittleCube.lo h) i
    have hhi : (c.hi i - c.lo i) * d.hi i + c.lo i = 1 := congrFun (congrArg LittleCube.hi h) i
    have := c.zero_le_lo i
    have := c.lo_lt_hi i
    have := c.hi_le_one i
    have := d.zero_le_lo i
    have := d.hi_le_one i
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  exact ⟨LittleCube.ext (funext fun i => (key i).1) (funext fun i => (key i).2.1),
    LittleCube.ext (funext fun i => (key i).2.2.1) (funext fun i => (key i).2.2.2)⟩

/-- A morphism with a right inverse has identity cubes and is undone on indices. -/
theorem exists_apply_eq_of_comp_eq_id {m n : LittleCubesTensor k} (f : m ⟶ n) (g : n ⟶ m)
    (h : f ≫ g = 𝟙 m) (a : Fin m) : ∃ b, Subtype.val (p := _) f a = some (b, LittleCube.unit) ∧
      Subtype.val (p := _) g b = some (a, LittleCube.unit) := by
  have := congrFun (congrArg Subtype.val h) a
  change Option.bind (Subtype.val (p := _) f a) _ = some (a, LittleCube.unit) at this
  obtain ⟨⟨b, c⟩, hf, hg⟩ := Option.bind_eq_some_iff.1 this
  obtain ⟨⟨a', d⟩, hd, he⟩ := Option.map_eq_some_iff.1 hg
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  obtain ⟨rfl, rfl⟩ := eq_unit_of_comp_eq_unit he
  exact ⟨b, hf, hd⟩

/-- The isomorphisms of the category of little cubes are the bijections of indices with the
identity cube at every point. -/
theorem isIso_iff_exists_equiv {m n : LittleCubesTensor k} (f : m ⟶ n) : IsIso f ↔
    ∃ e : Fin m ≃ Fin n, ∀ a, Subtype.val (p := _) f a = some (e a, LittleCube.unit) := by
  constructor
  · intro hf
    choose u hu hu' using exists_apply_eq_of_comp_eq_id f (inv f) (IsIso.hom_inv_id f)
    choose v hv hv' using exists_apply_eq_of_comp_eq_id (inv f) f (IsIso.inv_hom_id f)
    exact ⟨⟨u, v,
      fun a => congrArg Prod.fst (Option.some.inj ((hv (u a)).symm.trans (hu' a))),
      fun b => congrArg Prod.fst (Option.some.inj ((hu (v b)).symm.trans (hv' b)))⟩, hu⟩
  · rintro ⟨e, he⟩
    let g : Hom k n m := ⟨fun b => some (e.symm b, LittleCube.unit), fun a b j c d hab ha hb =>
      absurd (e.symm.injective ((congrArg Prod.fst (Option.some.inj ha)).trans
        (congrArg Prod.fst (Option.some.inj hb)).symm)) hab⟩
    have unit_comp : (LittleCube.unit : LittleCube k).comp LittleCube.unit = LittleCube.unit :=
      LittleCube.ext (by ext; simp [LittleCube.comp, LittleCube.unit])
        (by ext; simp [LittleCube.comp, LittleCube.unit])
    refine ⟨g, Subtype.ext (funext fun a => ?_), Subtype.ext (funext fun b => ?_)⟩
    · change Option.bind (Subtype.val (p := _) f a) _ = some (a, LittleCube.unit)
      rw [he a]
      change some (e.symm (e a), LittleCube.unit.comp LittleCube.unit) = _
      rw [e.symm_apply_apply, unit_comp]
    · change Option.map _ (Subtype.val (p := _) f (e.symm b)) = some (b, LittleCube.unit)
      rw [he, e.apply_symm_apply]
      exact congrArg (fun c => some (b, c)) unit_comp

end FoundationalLemmas.LittleCubes
