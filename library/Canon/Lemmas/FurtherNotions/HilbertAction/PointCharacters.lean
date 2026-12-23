/-
Additive functions on the coherent sheaves on the spaces of flags of ideals for the fixed points.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartCotangent
import Canon.Lemmas.FurtherNotions.HilbertAction.Devissage
import Canon.Lemmas.FurtherNotions.HilbertAction.GradedQuotients
import Canon.Lemmas.FurtherNotions.HilbertAction.TangentCharacters

/-!
# The characters at the fixed points

The sections of an equivariant coherent sheaf over the chart of a fixed point are a graded module.
Its Euler characteristic is additive.  It is `1` at the skyscraper sheaf of this point and `0` at
the other skyscraper sheaves, and at the structure sheaf it is the inverse of the class of the
tangent space.

## Main results

* `Supplements.HilbertKTheory.FixedFlag.exists_isCharacter`: the Euler characteristic.
* `Supplements.HilbertKTheory.FixedFlag.isAdditive`: it is additive.
* `Supplements.HilbertKTheory.FixedFlag.character_structureSheaf`: its value at the structure
  sheaf.
-/

noncomputable section

namespace Supplements.HilbertKTheory

open CategoryTheory Functions Site GradedModule

variable {s : Finset ℕ} {F G : Site s ⥤ ModuleCat.{0} ℂ}

namespace FixedFlag

variable (c : FixedFlag s)

/-- The chart of a fixed point with all degrees. -/
def degrees : Degree (piece c.frames) ⥤ Site s where
  obj v := c.site v.val
  map {v w} f := Hom.mk (A := c.site v.val) (B := c.site w.val) (subset_refl _) (Degree.elt f)
    (Degree.elt_mem f)
  map_id _ := hom_ext rfl
  map_comp f g := hom_ext (congrArg (· * Degree.elt g) (scale_one (Degree.elt f)).symm)

@[simp]
theorem fn_degrees_map {v w : Degree (piece c.frames)} (f : v ⟶ w) :
    Hom.fn (c.degrees.map f) = Degree.elt f := rfl

/-- The sections over the chart are a finitely generated graded module. -/
theorem isFinite (hF : IsCoherent F) : GradedModule.IsFinite (c.degrees ⋙ F) where
  linear a f g h hfg x :=
    congrArg (fun k : F.obj (c.degrees.obj _) ⟶ F.obj (c.degrees.obj _) => k x)
      (hF.linear a (c.degrees.map f) (c.degrees.map g) (c.degrees.map h) hfg)
  finite := by
    obtain ⟨n, w, x, hx⟩ := hF.finite (c.site 0)
    let ρ : ∀ v : ℤ × ℤ, (c.site 0).up v ⟶ c.site v := fun v =>
      homOf (subset_refl _) one_mem_piece (sub_eq_zero.2 (zero_add v).symm)
    let ρ' : ∀ v : ℤ × ℤ, c.site v ⟶ (c.site 0).up v := fun v =>
      homOf (subset_refl _) one_mem_piece (sub_eq_zero.2 (zero_add v))
    refine ⟨n, fun i => ⟨w i⟩, fun i => F.map (ρ (w i)) (x i),
      fun v (y : F.obj (c.site v.val)) => ?_⟩
    obtain ⟨f, hf⟩ := hx v.val (F.map (ρ' v.val) y)
    refine ⟨fun i => Degree.hom (Hom.fn (f i)) (mem_piece_sub (f i)), ?_⟩
    have h1 : F.map (ρ v.val) (F.map (ρ' v.val) y) = _ := congrArg (F.map (ρ v.val)) hf
    rw [HilbertKTheory.map_map, map_sum, HilbertKTheory.map_congr (g := 𝟙 _) (by simp [ρ, ρ']),
      F.map_id] at h1
    refine Eq.trans h1 (Finset.sum_congr rfl fun i _ => ?_)
    refine (HilbertKTheory.map_map _ _ _).trans (Eq.trans ?_ (HilbertKTheory.map_map _ _ _).symm)
    refine HilbertKTheory.map_congr ?_ _
    exact ((congrArg (· * _) (scale_one _)).trans (mul_one _)).trans
      ((congrArg (· * _) (map_one _)).trans (one_mul _)).symm

/-- Raising the degrees. -/
def degreesUp (w : ℤ × ℤ) : c.degrees ⋙ shift w ≅ Degree.up w ⋙ c.degrees :=
  NatIso.ofComponents (fun v => Iso.refl ((c.site v.val).up w)) fun {v v'} f => by
    have h : (c.degrees ⋙ shift w).map f = (Degree.up w ⋙ c.degrees).map f := hom_ext <| by
      rw [Functor.comp_map, Functor.comp_map, fn_degrees_map, Degree.elt_up]
      rfl
    rw [h]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem isKilled (hF : IsCoherent F) : IsKilled ∅ (c.degrees ⋙ F) := ⟨c.isFinite hF, by simp⟩

variable {K : Type*} [Field K] {q t : K} {e : (Degree (piece c.frames) ⥤ ModuleCat.{0} ℂ) → K}

/-- The Euler characteristic of the graded modules over the chart of a fixed point. -/
theorem exists_isCharacter (hq : ∀ w : ℤ × ℤ, q ^ w.1 * t ^ w.2 = 1 → w = 0) (hq0 : q ≠ 0)
    (ht0 : t ≠ 0) : ∃ e : (Degree (piece c.frames) ⥤ ModuleCat.{0} ℂ) → K,
      IsCharacter (fun w : ℤ × ℤ => q ^ w.1 * t ^ w.2) c.eval ∅ e := by
  refine GradedModule.exists_isCharacter (by simp) (fun v w => ?_) finite_generators.toFinset ∅
    ?_ ?_
  · rw [Prod.fst_add, Prod.snd_add, zpow_add₀ hq0, zpow_add₀ ht0, mul_mul_mul_comm]
  · rw [Set.union_empty, Set.Finite.coe_toFinset, adjoin_coeff]
  · intro x hx
    rw [Set.union_empty, Set.Finite.coe_toFinset] at hx
    obtain ⟨B, m, b, -, hmb, rfl⟩ := hx
    exact ⟨by rw [eval_coeff, if_neg hmb], _, coeff_mem_piece B m b, fun h =>
      hmb (degree_injective (sub_eq_zero.1 (hq _ h)))⟩

/-- The Euler characteristic over the chart of a fixed point is an additive function of the
sheaves. -/
theorem isAdditive (he : IsCharacter (fun w : ℤ × ℤ => q ^ w.1 * t ^ w.2) c.eval ∅ e) :
    IsAdditive q t fun F => e (c.degrees ⋙ F) where
  eq_add {F G H} hF hG hH f g w h := he.add (shortExact_whiskerLeft c.degrees h) (c.isKilled hG)
  eq_smul {F G} hF hG w i := by
    let j : c.degrees ⋙ G ≅ Degree.up w ⋙ c.degrees ⋙ F :=
      Functor.isoWhiskerLeft c.degrees i ≪≫ Functor.isoWhiskerRight (c.degreesUp w) F
    exact (he.isAdditiveOn.eq_of_isIso j.hom (c.isKilled hG)).trans (he.up w (c.isKilled hF))

/-- The sections of the skyscraper sheaf of degree zero are a line. -/
theorem finrank_skyscraper : Module.finrank ℂ (c.skyscraper.obj (c.site 0)) = 1 := by
  have hone : c.one ≠ 0 := fun h => by
    refine one_ne_zero (α := ℂ) ((map_one c.eval).symm.trans ((c.map_one_eq_zero (𝟙 _)).1 ?_))
    rw [h, map_zero]
  refine finrank_eq_one c.one hone fun y => ?_
  obtain ⟨h, rfl⟩ := c.exists_eq_map_one y
  let g : c.site 0 ⟶ c.site 0 := Hom.mk (subset_refl _) (Hom.fn h - c.eval (Hom.fn h) • 1)
    (sub_mem (Hom.mem h) (Submodule.smul_mem _ _ (Hom.mem (𝟙 (c.site 0)))))
  have h1 := c.isCoherent_skyscraper.linear (c.eval (Hom.fn h)) (𝟙 _) g h (add_sub_cancel _ _).symm
  have h2 : c.skyscraper.map g c.one = 0 := (c.map_one_eq_zero g).2 <| by
    rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self]
  refine ⟨c.eval (Hom.fn h), ?_⟩
  rw [h1, c.skyscraper.map_id]
  exact ((congrArg (_ + ·) h2).trans (add_zero _)).symm

/-- The skyscraper sheaf has no sections of other degrees. -/
theorem subsingleton_skyscraper {w : ℤ × ℤ} (hw : w ≠ 0) :
    Subsingleton (c.skyscraper.obj (c.site w)) :=
  subsingleton_of_forall_eq 0 fun y => by
    obtain ⟨h, rfl⟩ := c.exists_eq_map_one y
    have h1 := Hom.mem h
    rw [sub_zero] at h1
    exact (c.map_one_eq_zero h).2 (c.eval_eq_zero hw h1)

/-- The value of the Euler characteristic at the skyscraper sheaf of the point. -/
theorem character_skyscraper
    (he : IsCharacter (fun w : ℤ × ℤ => q ^ w.1 * t ^ w.2) c.eval ∅ e) :
    e (c.degrees ⋙ c.skyscraper) = 1 :=
  he.eq_one (c.isKilled c.isCoherent_skyscraper) c.finrank_skyscraper fun _ hv =>
    c.subsingleton_skyscraper hv

/-- The Euler characteristic vanishes at the skyscraper sheaves of the other points. -/
theorem character_skyscraper_of_ne {d : FixedFlag s} (h : c ≠ d)
    (he : IsCharacter (fun w : ℤ × ℤ => q ^ w.1 * t ^ w.2) c.eval ∅ e) :
    e (c.degrees ⋙ d.skyscraper) = 0 :=
  he.eq_zero (c.isKilled d.isCoherent_skyscraper) fun _ _ => ⟨𝟙 _, map_one _, d.eq_zero_of_ne h _⟩

/-- The functions modulo zero. -/
def toQuotient : c.degrees ⋙ structureSheaf s ⟶ quotient (piece c.frames) ⊥ where
  app _ := ModuleCat.ofHom (quotientMk ⊥)
  naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x =>
    congrArg (quotientMk ⊥)
      (Subtype.ext (congrArg (· * Degree.elt f) (res_self (subset_refl _) x.1)))

instance : IsIso c.toQuotient := by
  have := mono_of_injective c.toQuotient fun v => (injective_iff_map_eq_zero _).2 fun x hx =>
    Subtype.ext (Ideal.mem_bot.1 (quotientMk_eq_zero.1 hx))
  have := epi_of_surjective c.toQuotient fun v => quotientMk_surjective
  exact isIso_of_mono_of_epi _

/-- **The value of the Euler characteristic at the structure sheaf** is the inverse of the class of
the tangent space. -/
theorem character_structureSheaf [Algebra.FormallySmooth ℂ (Functions c.frames)] (hq0 : q ≠ 0)
    (ht0 : t ≠ 0) (he : IsCharacter (fun w : ℤ × ℤ => q ^ w.1 * t ^ w.2) c.eval ∅ e) {V : Type*}
    [AddCommGroup V] [Module ℂ V] {T : ℤ × ℤ → Submodule ℂ V}
    (hT : ∀ w, Module.finrank ℂ (tangentPart c.frames w) = Module.finrank ℂ (T (-w))) :
    e (c.degrees ⋙ structureSheaf s) * FurtherNotions.HilbertAction.exteriorClass q t T = 1 := by
  obtain ⟨n, a, hy⟩ := exists_coordinates c.eval_coeff
  have h1 := he.mul_prod_eq_one (fun χ hχ x hx => c.eval_eq_zero hχ hx) (by simp) (fun v w => by
    rw [Prod.fst_add, Prod.snd_add, zpow_add₀ hq0, zpow_add₀ ht0, mul_mul_mul_comm])
    (fun i => coeff_mem_piece _ _ _) hy.map_eq_zero hy.exists_mul_mem_span
    hy.exists_mul_mem_span_range
  rw [he.isAdditiveOn.eq_of_isIso c.toQuotient (c.isKilled (isCoherent_structureSheaf s))]
  let χ : Fin n → ℤ × ℤ := fun i => degree (a i).2.1 - degree ((a i).2.2 : ℕ × ℕ)
  rw [FurtherNotions.HilbertAction.exteriorClass_eq_prod (D := Finset.univ.val.map fun i => -χ i)]
  · rw [Multiset.map_map]
    exact h1
  · intro w
    have h2 := (card_degree_eq_finrank c.eval_coeff hy (-w)).trans (hT (-w))
    rw [neg_neg] at h2
    rw [← h2, Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    exact congrArg Multiset.card (Multiset.filter_congr fun i _ =>
      neg_eq_iff_eq_neg.symm.trans eq_comm)

end FixedFlag

end Supplements.HilbertKTheory

end
