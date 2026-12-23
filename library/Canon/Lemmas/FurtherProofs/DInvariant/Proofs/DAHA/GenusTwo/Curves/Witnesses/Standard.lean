import Canon.DAHA.GenusTwo.Curves
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.DAHA.GenusTwo.StandardCurves

/-!
# Six curves on the standard surface of genus two

* `FurtherProofs.DInvariant.GenusTwoDAHA.StandardSurface.isStandardLoopSystem_standardLoops`: the
  seams and the ovals on the axis form a standard system. -/

noncomputable section

namespace FurtherProofs.DInvariant.GenusTwoDAHA

open _root_.GenusTwoDAHA

namespace StandardSurface

open _root_.Surface

open scoped Manifold ContDiff

/-- The six curves form a standard system, for any structure of closed oriented surface of genus
two on the standard surface. -/
theorem isStandardLoopSystem_standardLoops (Sg : Surface.ClosedOriented (standard 2) 2) :
    IsStandardLoopSystem Sg standardLoops :=
  ⟨isSmoothLoop_standardLoops, pairwise_disjoint_seam, pairwise_disjoint_oval,
    isConnected_compl_seam, isPantsDecomposition_seam, disjoint_seam_oval, crossOnce_seam_oval⟩

end StandardSurface

end FurtherProofs.DInvariant.GenusTwoDAHA

end
