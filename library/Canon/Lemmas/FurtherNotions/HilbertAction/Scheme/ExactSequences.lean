import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.Coherence
import Canon.Lemmas.FurtherNotions.QuasicoherentCharts.QuasiIso

/-!
# Exact sequences of equivariant sheaves on the spaces of flags

A sequence of equivariant quasi-coherent sheaves is exact if and only if the sections of each degree
over the charts are.

## Main results

* `Supplements.HilbertKTheory.shortExact_siteMap_iff`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GluedSpectra ComplementaryLemmas
open AlgebraicGeometry.Scheme.Modules

namespace Supplements.HilbertKTheory

open Functions Site

attribute [local instance] semilatticeSupChartSet

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {s : Finset ℕ}

/-- Sequences of functors are exact if and only if their values are. -/
theorem shortExact_iff_forall_app {S : ShortComplex (Site s ⥤ ModuleCat.{0} ℂ)} :
    S.ShortExact ↔ ∀ A, Function.Injective (S.f.app A) ∧
      Function.Exact (S.f.app A) (S.g.app A) ∧ Function.Surjective (S.g.app A) := by
  have h : JointlyReflectIsomorphisms fun A => (evaluation (Site s) (ModuleCat.{0} ℂ)).obj A :=
    ⟨fun f h => (NatTrans.isIso_iff_isIso_app f).2 h⟩
  refine (h.shortExact_iff S).trans (forall_congr' fun A => ?_)
  exact ⟨fun h => ⟨h.moduleCat_injective_f,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h.exact,
    h.moduleCat_surjective_g⟩,
    fun ⟨hf, h, hg⟩ => ModuleCat.shortComplex_shortExact (S.map ((evaluation _ _).obj A)) h hf hg⟩

variable {E F G : EquivariantQcSheaf torus (flagOver s)} {f : E ⟶ F} {g : F ⟶ G} (M : ChartSet s)

theorem chartMap_mem_degreePart (f : E ⟶ F) (w : ℤ × ℤ) (m : ChartSections E.sheaf M)
    (hm : m ∈ degreePart E.equivariance M w) :
    chartMap f.hom M m ∈ degreePart F.equivariance M w :=
  ((siteMap f).app (M, w) ⟨m, hm⟩).2

theorem exact_chartMap_iff : Function.Exact (chartMap f.hom M) (chartMap g.hom M) ↔
    ∀ w, Function.Exact ((siteMap f).app (M, w)) ((siteMap g).app (M, w)) := by
  refine (DirectSum.exact_iff_forall_mem (degreePart E.equivariance M) (degreePart F.equivariance M)
    (degreePart G.equivariance M) (chartMap_mem_degreePart M f) (chartMap_mem_degreePart M g)).trans
      (forall_congr' fun w => ⟨fun h m => ?_, fun h m hm => ?_⟩)
  · refine Subtype.ext_iff.trans ((h m.1 m.2).trans ?_)
    exact ⟨fun ⟨l, hl, e⟩ => ⟨⟨l, hl⟩, Subtype.ext e⟩,
      fun ⟨l, e⟩ => ⟨l.1, l.2, congrArg Subtype.val e⟩⟩
  · refine (Subtype.ext_iff.symm.trans (h ⟨m, hm⟩)).trans ?_
    exact ⟨fun ⟨l, e⟩ => ⟨l.1, l.2, congrArg Subtype.val e⟩,
      fun ⟨l, hl, e⟩ => ⟨⟨l, hl⟩, Subtype.ext e⟩⟩

theorem decompose_chartMap (f : E ⟶ F) (m : ChartSections E.sheaf M) (w : ℤ × ℤ) :
    (DirectSum.decompose (degreePart F.equivariance M) (chartMap f.hom M m) w :
      ChartSections F.sheaf M) =
        chartMap f.hom M (DirectSum.decompose (degreePart E.equivariance M) m w) :=
  DirectSum.coe_decompose_map _ _ Function.injective_id (chartMap_mem_degreePart M f) m rfl

theorem injective_chartMap_iff : Function.Injective (chartMap f.hom M) ↔
    ∀ w, Function.Injective ((siteMap f).app (M, w)) := by
  refine ⟨fun h w l m e => Subtype.ext (h (congrArg Subtype.val e)),
    fun h => (injective_iff_map_eq_zero _).2 fun m hm => ?_⟩
  refine (DirectSum.decompose (degreePart E.equivariance M)).injective <| DFinsupp.ext fun w =>
    h w (Subtype.ext ((decompose_chartMap M f m w).symm.trans ?_))
  rw [hm, DirectSum.decompose_zero, DirectSum.decompose_zero]
  exact (map_zero (chartMap f.hom M)).symm

theorem surjective_chartMap_iff : Function.Surjective (chartMap f.hom M) ↔
    ∀ w, Function.Surjective ((siteMap f).app (M, w)) := by
  refine ⟨fun h w n => ?_, fun h n => ?_⟩
  · obtain ⟨m, hm⟩ := h n.1
    refine ⟨DirectSum.decompose (degreePart E.equivariance M) m w, Subtype.ext ?_⟩
    refine (decompose_chartMap M f m w).symm.trans ?_
    rw [hm, DirectSum.decompose_of_mem_same _ n.2]
  · induction n using DirectSum.Decomposition.inductionOn (degreePart F.equivariance M) with
    | zero => exact ⟨0, map_zero _⟩
    | @homogeneous w n =>
      obtain ⟨m, hm⟩ := h w n
      exact ⟨m.1, congrArg Subtype.val hm⟩
    | add n n' hn hn' =>
      obtain ⟨m, rfl⟩ := hn
      obtain ⟨m', rfl⟩ := hn'
      exact ⟨m + m', map_add _ _ _⟩

theorem siteMap_comp_eq_zero_iff : siteMap f ≫ siteMap g = 0 ↔ f.hom ≫ g.hom = 0 := by
  refine ⟨fun h => QuasicoherentCharts.hom_ext_of_app (isAffineOpen_chart _) exists_mem_openChart
    fun M => ?_, fun h => NatTrans.ext (funext fun A => ModuleCat.hom_ext (LinearMap.ext fun m =>
      Subtype.ext congr(($h).app (openChart A.1) m.1)))⟩
  refine linearMap_ext_degreePart (f := (chartMap (f.hom ≫ g.hom) M).restrictScalars ℂ)
    (g := 0) fun w m hm => ?_
  exact congrArg Subtype.val congr(($h).app (M, w) ⟨m, hm⟩)

/-- **A sequence of equivariant sheaves is exact if and only if its sections of each degree over the
charts are.** -/
theorem shortExact_siteMap_iff {w : f.hom ≫ g.hom = 0} {w' : siteMap f ≫ siteMap g = 0} :
    (ShortComplex.mk (siteMap f) (siteMap g) w').ShortExact ↔
      (ShortComplex.mk f.hom g.hom w).ShortExact := by
  have (E : EquivariantQcSheaf torus (flagOver s)) : E.sheaf.IsQuasicoherent := E.quasicoherent
  rw [shortExact_iff_forall_app, QuasicoherentCharts.shortExact_iff_forall_sections
    (h₁ := E.quasicoherent) (h₂ := F.quasicoherent) (h₃ := G.quasicoherent)
    (isAffineOpen_chart _) exists_mem_openChart]
  refine Iff.trans ?_ (forall_congr' fun M => and_congr (injective_chartMap_iff M)
    (and_congr (exact_chartMap_iff M) (surjective_chartMap_iff M))).symm
  exact ⟨fun h M => ⟨fun w => (h (M, w)).1, fun w => (h (M, w)).2.1, fun w => (h (M, w)).2.2⟩,
    fun h A => ⟨(h A.1).1 A.2, (h A.1).2.1 A.2, (h A.1).2.2 A.2⟩⟩

end Supplements.HilbertKTheory

end
