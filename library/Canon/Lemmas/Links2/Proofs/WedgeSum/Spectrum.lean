/-
The wedge of two spectra, in the proofs and officially.
-/
import Canon.Lemmas.CobordismProgram.SphereGamma.WedgeSqueeze
import Canon.Lemmas.Links2.SpectrumWedge

/-!
# The wedge of two spectra

The proofs recognise a spectrum as the wedge of two spectra by maps from and to the two summands.
This says that the maps from the summands make the spectrum isomorphic to the official wedge, and
that the maps to the summands collapse the other summand.

## Main results

* `Published2.Links.SpectrumWedge.isWedge_iff`: the comparison.
-/

open CategoryTheory CobordismProgram.SphereGamma SequentialSpectrum Topology

namespace Published2.Links.SpectrumWedge

variable {U V W : SequentialSpectrum.{0}}

/-- The two summands as a family of spectra. -/
def summand (U V : SequentialSpectrum.{0}) : Bool → SequentialSpectrum.{0}
  | false => U
  | true => V

/-- The two inclusions as a family of maps of spectra. -/
def incl (i : U ⟶ W) (j : V ⟶ W) : ∀ b, summand U V b ⟶ W
  | false => i
  | true => j

/-- The map from the wedge sum of the `n`-th spaces that the inclusions of the summands define. -/
def fromWedge (i : U ⟶ W) (j : V ⟶ W) (n : ℕ) :
    WedgeSum.Wedge (fun b => (summand U V b).base n) → W.space n :=
  Quot.lift (Sum.elim (fun _ => W.base n) fun z => Hom.app (incl i j z.1) n z.2) <| by
    rintro _ _ ⟨b, rfl, rfl⟩
    exact ((incl i j b).app_base n).symm

/-- A subset of the wedge sum is open when its intersections with the summands are. -/
theorem isOpen_iff {n : ℕ} {A : Set (WedgeSum.Wedge fun b => (summand U V b).base n)} :
    IsOpen A ↔ ∀ b, IsOpen (WedgeSum.inclusion (fun b => (summand U V b).base n) b ⁻¹' A) :=
  ⟨fun h b => h.preimage (WedgeSum.inclusion _ b).continuous, fun h => isOpen_coinduced.2
    (isOpen_sum_iff.2 ⟨isOpen_discrete _, isOpen_sigma_iff.2 fun b => h b⟩)⟩

/-- The `n`-th space has the quotient topology of the two summands exactly when the map from the
wedge sum is a quotient map. -/
theorem isQuotientMap_fromWedge_iff (i : U ⟶ W) (j : V ⟶ W) (n : ℕ) :
    IsQuotientMap (fromWedge i j n) ↔ IsQuotientMap (Sum.elim (Hom.app i n) (Hom.app j n)) := by
  rw [isQuotientMap_iff, isQuotientMap_iff, isCoinducing_iff, isCoinducing_iff]
  refine and_congr (forall_congr' fun A => ?_) ⟨fun h y => ?_, fun h y => ?_⟩
  · rw [isOpen_iff, isOpen_sum_iff, Bool.forall_bool]
    rfl
  · obtain ⟨x, rfl⟩ := h y
    induction x using Quot.ind with
    | mk a =>
      rcases a with _ | ⟨_ | _, x⟩
      exacts [⟨.inl (U.base n), i.app_base n⟩, ⟨.inl x, rfl⟩, ⟨.inr x, rfl⟩]
  · obtain ⟨x | x, rfl⟩ := h y
    exacts [⟨WedgeSum.inclusion _ false x, rfl⟩, ⟨WedgeSum.inclusion _ true x, rfl⟩]

/-- The map from the wedge sum is the only one with the given values on the summands. -/
theorem eq_fromWedge {i : U ⟶ W} {j : V ⟶ W} {n : ℕ}
    {f : WedgeSum.Wedge (fun b => (summand U V b).base n) → W.space n}
    (hf : ∀ b x, f (WedgeSum.inclusion _ b x) = Hom.app (incl i j b) n x) :
    f = fromWedge i j n := by
  funext a
  induction a using Quot.ind with
  | mk a =>
    rcases a with _ | ⟨b, x⟩
    · have h : Quot.mk _ (.inl PUnit.unit) =
          WedgeSum.inclusion (fun b => (summand U V b).base n) false (U.base n) :=
        Quot.sound ⟨false, rfl, rfl⟩
      exact (congrArg f h).trans ((hf false _).trans (i.app_base n))
    · exact hf b x

/-- Maps `i`, `j` of two spectra to a spectrum and maps `p`, `q` back make it a wedge in the sense
of the proofs exactly when the maps `i` and `j` identify each of its spaces with the official wedge
sum of the two summands, and `p` and `q` are the identity of one summand and constant on the
other. -/
theorem isWedge_iff_level (i : U ⟶ W) (j : V ⟶ W) (p : W ⟶ U) (q : W ⟶ V) :
    IsWedge U V W i j p q ↔
      (∀ n, ∃ e : WedgeSum.Wedge (fun b => (summand U V b).base n) ≃ₜ W.space n,
        ∀ b x, e (WedgeSum.inclusion _ b x) = Hom.app (incl i j b) n x) ∧
      (i ≫ p = 𝟙 U ∧ j ≫ q = 𝟙 V) ∧
        ∀ n, (∀ y, Hom.app p n (Hom.app j n y) = U.base n) ∧
          ∀ x, Hom.app q n (Hom.app i n x) = V.base n := by
  constructor
  · intro h
    refine ⟨fun n => ?_, ⟨SequentialSpectrum.hom_ext h.fst_inl,
      SequentialSpectrum.hom_ext h.snd_inr⟩, fun n => ⟨h.fst_inr n, h.snd_inl n⟩⟩
    have hq := (isQuotientMap_fromWedge_iff i j n).2 (h.isQuotientMap n)
    refine ⟨(isHomeomorph_iff_isQuotientMap_injective.2 ⟨hq, ?_⟩).homeomorph _, fun _ _ => rfl⟩
    let g (a : U.space n ⊕ V.space n) : WedgeSum.Wedge fun b => (summand U V b).base n :=
      Sum.elim (WedgeSum.inclusion _ false) (WedgeSum.inclusion _ true) a
    have hbase (b : Bool) : WedgeSum.inclusion (fun b => (summand U V b).base n) b
        ((summand U V b).base n) = Quot.mk _ (.inl PUnit.unit) := (Quot.sound ⟨b, rfl, rfl⟩).symm
    have hg (a) : ∃ x, g x = a := by
      induction a using Quot.ind with
      | mk a =>
        rcases a with _ | ⟨_ | _, x⟩
        exacts [⟨.inl (U.base n), hbase false⟩, ⟨.inl x, rfl⟩, ⟨.inr x, rfl⟩]
    have hgf (x) : fromWedge i j n (g x) = Sum.elim (Hom.app i n) (Hom.app j n) x := by
      rcases x with x | x <;> rfl
    intro a a' haa
    obtain ⟨x, rfl⟩ := hg a
    obtain ⟨x', rfl⟩ := hg a'
    rw [hgf, hgf] at haa
    exact h.sumElim_eq (T := WedgeSum.Wedge fun b => (summand U V b).base n)
      (fun x => WedgeSum.inclusion (fun b => (summand U V b).base n) false x)
      (fun x => WedgeSum.inclusion (fun b => (summand U V b).base n) true x)
      ((hbase false).trans (hbase true).symm) haa
  · rintro ⟨h, ⟨hp, hq⟩, h0⟩
    refine ⟨fun n x => congrArg (fun f : U ⟶ U => Hom.app f n x) hp,
      fun n y => congrArg (fun f : V ⟶ V => Hom.app f n y) hq, fun n => (h0 n).1, fun n => (h0 n).2,
      fun n => (isQuotientMap_fromWedge_iff i j n).1 ?_⟩
    obtain ⟨e, he⟩ := h n
    rw [← eq_fromWedge he]
    exact e.isQuotientMap

/-- Maps `i`, `j` of two spectra to a spectrum come from an isomorphism with the official wedge
exactly when they identify each space of the spectrum with the wedge sum of the two summands. -/
theorem exists_iso_iff (i : U ⟶ W) (j : V ⟶ W) :
    (∃ e : Published2.SpectrumWedge.wedge (summand U V) ≅ W,
        ∀ b, Published2.SpectrumWedge.inclusion (summand U V) b ≫ e.hom = incl i j b) ↔
      ∀ n, ∃ e : WedgeSum.Wedge (fun b => (summand U V b).base n) ≃ₜ W.space n,
        ∀ b x, e (WedgeSum.inclusion _ b x) = Hom.app (incl i j b) n x := by
  constructor
  · rintro ⟨e, he⟩ n
    exact ⟨{
      toFun := Hom.app e.hom n
      invFun := Hom.app e.inv n
      left_inv := fun x => congrArg (fun f => Hom.app f n x) e.hom_inv_id
      right_inv := fun x => congrArg (fun f => Hom.app f n x) e.inv_hom_id
      continuous_toFun := (Hom.app e.hom n).continuous
      continuous_invFun := (Hom.app e.inv n).continuous },
      fun b x => congrArg (fun f => Hom.app f n x) (he b)⟩
  · intro h
    choose e he using h
    obtain ⟨g, hg, -⟩ := Published2.SpectrumWedge.existsUnique_desc (summand U V) W (incl i j)
    have hge (n x) : Hom.app g n x = e n x := congrFun
      ((eq_fromWedge fun b x => congrArg (fun f => Hom.app f n x) (hg b)).trans
        (eq_fromWedge (he n)).symm) x
    have hes (n x) : Hom.app g n ((e n).symm x) = x := (hge n _).trans ((e n).apply_symm_apply x)
    exact ⟨{
      hom := g
      inv :=
        { app := fun n => ⟨(e n).symm, (e n).symm.continuous⟩
          app_base := fun n => (e n).symm_apply_eq.2 ((g.app_base n).symm.trans (hge n _))
          app_structMap := fun n t x => (e (n + 1)).symm_apply_eq.2 <|
            ((g.app_structMap n t _).trans (congrArg (fun y => W.structMap n (t, y))
              (hes n x))).symm.trans (hge (n + 1) _) }
      hom_inv_id := SequentialSpectrum.hom_ext fun n x => (e n).symm_apply_eq.2 (hge n x)
      inv_hom_id := SequentialSpectrum.hom_ext hes }, hg⟩

/-- **Wedges of two spectra.**  Maps `i`, `j` of two spectra to a spectrum and maps `p`, `q` back
make it a wedge in the sense of the proofs exactly when `i` and `j` make it isomorphic to the
official wedge of the two spectra, and `p` and `q` are the identity of one summand and constant on
the other. -/
theorem isWedge_iff (i : U ⟶ W) (j : V ⟶ W) (p : W ⟶ U) (q : W ⟶ V) :
    IsWedge U V W i j p q ↔
      (∃ e : Published2.SpectrumWedge.wedge (summand U V) ≅ W,
        ∀ b, Published2.SpectrumWedge.inclusion (summand U V) b ≫ e.hom = incl i j b) ∧
      (i ≫ p = 𝟙 U ∧ j ≫ q = 𝟙 V) ∧
        ∀ n, (∀ y, Hom.app p n (Hom.app j n y) = U.base n) ∧
          ∀ x, Hom.app q n (Hom.app i n x) = V.base n := by
  rw [isWedge_iff_level, exists_iso_iff]

end Published2.Links.SpectrumWedge
