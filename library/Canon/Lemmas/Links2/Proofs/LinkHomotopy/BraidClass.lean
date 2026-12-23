/-
The link-homotopy class of the geometric braid of a loop of configurations.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Restrict
import Canon.Lemmas.Links2.Proofs.Braid.ConfigurationErasing
import Canon.Lemmas.Links2.Proofs.LinkHomotopy.StringLinkMap

/-!
# Braids up to link homotopy

A loop of configurations of points of the disc gives a geometric braid, whose strands form a
configuration of strands in the cylinder.  Up to link homotopy this is a homomorphism from the
fundamental group of the configurations of points to the group of classes of the proofs, and it is
onto: up to link homotopy every string link is a braid.

## Main definitions and results

* `braidClass`: the homomorphism; `braidClass_surjective`.
* `restrictHom_braidClass`: deleting strands is forgetting points.
-/

open Set Function MulOpposite
open scoped unitInterval
open DiscStringLink (openDisc centres)
open LinkHomotopy

noncomputable section

namespace Published2.Links.BraidClass

open EraseStrand
open _root_.Published2.Links.StringLinkMap

variable {n m : ℕ} {p : Fin n ↪ openDisc}

/-- The configurations of `n` points of the closed disc. -/
abbrev DiscConf (n : ℕ) : TopCat :=
  TopCat.configurationSpace (Fin n) (Metric.closedBall (0 : ℂ) 1)

/-- The strands of the geometric braid of a loop of configurations of points. -/
def ofLoop (l : Path (points p) (points p)) : Config (centres p) :=
  (equiv (centres p)).symm (Published2.StringLinkMap.ofLoop l)

/-- The strand over a moving point. -/
theorem ofLoop_path (l : Path (points p) (points p)) (i : Fin n) (t : I) :
    (ofLoop l).path i t = (((l t).1 i : ℂ), (t : ℝ)) :=
  rfl

/-- Homotopic loops have link-homotopic braids. -/
theorem homotopic_ofLoop {l l' : Path (points p) (points p)} (h : l.Homotopic l') :
    (ofLoop l).Homotopic (ofLoop l') := by
  obtain ⟨H⟩ := h
  have h0 : ofLoop (H.eval 0) = ofLoop l := by rw [H.eval_zero]
  have h1 : ofLoop (H.eval 1) = ofLoop l' := by rw [H.eval_one]
  rw [← h0, ← h1]
  refine Config.homotopic_of_family (fun u => ofLoop (H.eval u)) fun i => ?_
  exact (continuous_subtype_val.comp ((continuous_apply i).comp
    (continuous_induced_dom.comp H.continuous))).prodMk (continuous_subtype_val.comp continuous_snd)

/-- The braid of one loop after another is the stack of their braids. -/
theorem ofLoop_trans (l l' : Path (points p) (points p)) :
    ofLoop (l.trans l') = (ofLoop l).stack (ofLoop l') := by
  ext1 i t
  rcases le_or_gt (t : ℝ) (1 / 2) with h | h
  · rw [Config.stack_path_of_le _ _ i h (s := ⟨2 * t, by linarith [t.2.1], by linarith⟩) rfl,
      ofLoop_path, ofLoop_path, Path.trans_apply, dif_pos h]
    exact Prod.ext rfl (by simp [Config.lower])
  · rw [Config.stack_path_of_lt _ _ i h (s := ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩) rfl,
      ofLoop_path, ofLoop_path, Path.trans_apply, dif_neg h.not_ge]
    exact Prod.ext rfl (by simp [Config.upper]; ring)

/-- Every monotone configuration of strands is the braid of a loop of configurations of points. -/
theorem exists_ofLoop_eq {c : Config (centres p)} (hc : c.IsMonotone) :
    ∃ l : Path (points p) (points p), ofLoop l = c := by
  refine ⟨⟨⟨fun t => ⟨fun i => ⟨(c.path i t).1, (c.mem i t).1⟩, fun i j h => ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩
  · by_contra hij
    exact hc.fst_ne hij t (congrArg Subtype.val h :)
  · exact continuous_induced_rng.2 <| continuous_pi fun i =>
      (continuous_fst.comp (c.path i).continuous).subtype_mk _
  · exact Subtype.ext (funext fun i => Subtype.ext (by simp [points]))
  · exact Subtype.ext (funext fun i => Subtype.ext (by simp [points]))
  · exact Config.ext fun i t => Prod.ext rfl (hc i t).symm

variable (p) in
/-- The class of the geometric braid of a loop of configurations of points of the disc, as a
homomorphism on the fundamental group of the configurations, where the left loop runs first. -/
def braidClass : (FundamentalGroup (DiscConf n) (points p))ᵐᵒᵖ →* ConfigClass p where
  toFun g := Quotient.lift (fun l => ConfigClass.mk (ofLoop l))
    (fun _ _ h => ConfigClass.mk_eq_mk_iff.2 (homotopic_ofLoop h)) (unop g)
  map_one' := rfl
  map_mul' a b := by
    obtain ⟨l, rfl⟩ := exists_loopClass_eq a
    obtain ⟨l', rfl⟩ := exists_loopClass_eq b
    exact congrArg ConfigClass.mk (ofLoop_trans l l')

/-- The class of the braid of a loop. -/
theorem braidClass_loopClass (l : Path (points p) (points p)) :
    braidClass p (loopClass l) = ConfigClass.mk (ofLoop l) :=
  rfl

/-- **Up to link homotopy every configuration of strands is a braid.** -/
theorem braidClass_surjective : Surjective (braidClass p) := by
  intro x
  obtain ⟨c, rfl⟩ := x.exists_mk_eq
  obtain ⟨b, hb, h⟩ := Config.exists_isMonotone_homotopic (centres_mem_ball p)
    (centres_injective p) c
  obtain ⟨l, rfl⟩ := exists_ofLoop_eq hb
  exact ⟨loopClass l, ConfigClass.mk_eq_mk_iff.2 h.symm⟩

/-! ### Deleting strands -/

/-- The points of a configuration picked out by an injection. -/
def forget {ι κ X : Type*} [TopologicalSpace X] (f : κ ↪ ι) :
    C(TopCat.configurationSpace ι X, TopCat.configurationSpace κ X) where
  toFun w := ⟨w.1 ∘ f, w.2.comp f.injective⟩
  continuous_toFun := continuous_induced_rng.2
    (continuous_pi fun k => (continuous_apply (f k)).comp continuous_induced_dom)

/-- Forgetting points of a loop of configurations. -/
def forgetHom (f : Fin m ↪ Fin n) : (FundamentalGroup (DiscConf n) (points p))ᵐᵒᵖ →*
    (FundamentalGroup (DiscConf m) (points (f.trans p)))ᵐᵒᵖ :=
  MonoidHom.op (FundamentalGroup.mapOfEq (forget f) rfl)

/-- The loop of the points that are kept. -/
theorem forgetHom_loopClass (f : Fin m ↪ Fin n) {l : Path (points p) (points p)}
    {l' : Path (points (f.trans p)) (points (f.trans p))} (h : ∀ t, forget f (l t) = l' t) :
    forgetHom f (loopClass l) = loopClass l' :=
  op_mapOfEq_loopClass_eq h

/-- **Deleting strands of a braid is forgetting points.** -/
theorem restrictHom_braidClass (f : Fin m ↪ Fin n)
    (g : (FundamentalGroup (DiscConf n) (points p))ᵐᵒᵖ) :
    restrictHom f (braidClass p g) = braidClass (f.trans p) (forgetHom f g) := by
  obtain ⟨l, rfl⟩ := exists_loopClass_eq g
  rw [forgetHom_loopClass f (l' := l.map (forget f).continuous) fun _ => rfl]
  rfl

end Published2.Links.BraidClass
