/-
A saddle from a twisted fused knot to a torus knot beside the knot of Hayden and Sundberg.
-/
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.BesideSurface
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.MovedApart
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.WindowSaddle
import Canon.Lemmas.FurtherProofs.HaydenSundberg.BandCut.Proofs.TwistedSaddle
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.KnotDrawing
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.SplitPosition
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TorusKnotCobordism
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TwistedUnknot.TorusKnot

/-!
# A saddle and a tube

The band of a twisted fused knot is cut by a saddle.  The link that remains is isotopic to a torus
knot beside the knot of Hayden and Sundberg, drawn far to the right.  A surface without births leads
from the torus knot to the empty link.  The saddle and this surface together are a cobordism between
knots, of genus `g` if there are `g` turns at the first two rings together.

## Main result

* `FurtherProofs.ExoticSurfaces.exists_saddle_tube`.
-/

noncomputable section

open scoped Manifold
open AlgebraicTopology BarNatan FarFloer.HaydenSundberg Knot Lasagna Lasagna.GlTwo Set
open Knot.HaydenSundberg FurtherProofs.HaydenSundberg

namespace FurtherProofs.ExoticSurfaces

/-- **A saddle to a torus knot beside the knot of Hayden and Sundberg**, drawn as far to the right
as wanted, and a surface `C` without births that ends the torus knot.  With tracks they are a
cobordism between knots, of genus `g` if there are `g` turns at the first two rings together. -/
theorem exists_saddle_tube {g : ℕ} {t : Fin 4 → ℤ} (ht : t 0 + t 1 = g) {J : Link (𝓡 3) R3 1}
    {D : Diagram.PlaneDiagram 1} {comp : knotPD.Dart → Fin 1} {par : knotPD.Dart → ℝ}
    (hm : knotPD.IsMarking knotCode.2 D comp par) (hJ : D.IsDiagramOf J) :
    ∃ (A B : DrawnRecord) (C : LinkCobordism A.link B.link), A.frame.n = 1 ∧
      (∀ c, A.diagram.toCode.1.sign A.diagram.toCode.2 c = 1) ∧ B.frame.n = 0 ∧
      C.reverse.HasPosHessian ∧ eulerCharacteristic C.surface =
        A.diagram.toCode.1.numCircles (fun _ => false) - A.diagram.toCode.1.numCrossings ∧
      ∀ b : ℝ, ∃ (Y : DrawnRecord) (V : OrientedTangleDiagram []) (u : A.diagram.Union Y.diagram V)
        (h : A.IsLeftOf Y)
        (S : LinkCobordism (twistedLink isTwistSites_ringSite disjoint_ringedKnot t)
          (A.beside Y u h).link) (R : LinkCobordism Y.link J),
        Y.IsFarRight b ∧ IsSaddleLike S.reverse ∧ R.IsTrack ∧
        ∀ {V' : OrientedTangleDiagram []} (u' : B.diagram.Union Y.diagram V') (h' : B.IsLeftOf Y)
          (hav : C.AvoidsLink Y.link) (I : LinkCobordism (B.beside Y u' h').link Y.link),
          I.IsTrack →
          (∀ p : (S.stack (LinkCobordism.stack (L₁ := (B.beside Y u' h').link)
            (C.beside Y.link hav) (I.stack R))).surface, ∃ q ∈ connectedComponent p, q.1.2 = 0) ∧
          eulerCharacteristic (S.stack (LinkCobordism.stack (L₁ := (B.beside Y u' h').link)
            (C.beside Y.link hav) (I.stack R))).surface = -2 * g := by
  have hgcd : Int.gcd (2 * g + 1 : ℕ) 2 = 1 := by
    rw [Int.gcd_comm, ← Int.isCoprime_iff_gcd_eq_one]
    exact ⟨-g, 1, by push_cast; ring⟩
  obtain ⟨A, B, C, hA, hpos, -, hB, hC, hbot, hχ, hχ', hT⟩ :=
    exists_torusKnot_cobordism ⟨g, rfl⟩ hgcd
  refine ⟨A, B, C, hA, hpos, hB, hC, hχ', fun b => ?_⟩
  obtain ⟨X, Y, F, G, E, s, W, L, hL, ρ, σ, -, hs, hW, hE, hround, hρ, hσ⟩ :=
    exists_isSaddleStep_twisted t
  obtain ⟨V, hV, U, hVr, hU, h0, h1, hU0, hU1⟩ := exists_isotopicB_beside hL hround t
    (a := -200) (by norm_num)
  -- the torus knot on the left and `J` on the right
  have hsep : IsSeparated ⟨1, U.component 1⟩ ⟨1, U.component 0⟩ := ⟨-100, fun x hx => by
      obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hx
      exact (h1 s).2.trans_lt (by norm_num), fun x hx => by
      obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hx
      exact lt_of_lt_of_le (by norm_num) (h0 s).1⟩
  have hjoin : (SpaceLink.join ⟨1, U.component 1⟩ ⟨1, U.component 0⟩ hsep).2 =
      U.sublink (Equiv.swap (0 : Fin 2) 1).toEmbedding := Link.ext fun i s => by
    refine Fin.addCases (m := 1) (n := 1) (fun i => ?_) (fun i => ?_) i <;>
      obtain rfl := Subsingleton.elim i 0
    · exact Link.append_castAdd _ _ hsep.disjoint 0 s
    · exact Link.append_natAdd _ _ hsep.disjoint 0 s
  have htorus : ∀ k : ℤ, 2 * (t 0 + t 1) + 1 = k → ∀ h : Int.gcd k 2 = 1,
      (U.component 1).toSphere.IsotopicB (torusKnot k 2 h) := by
    rintro _ rfl h
    have hg : Int.gcd 2 (2 * (t 0 + t 1) + 1) = 1 := Int.gcd_comm _ _ ▸ h
    exact hU1.symm.toSphere.trans ((isotopicB_torusKnot_twistedLink hV hVr _ hg).trans
      (torusKnot_isotopic_swap _ _ hg h))
  obtain ⟨Q, hQ⟩ := hT (htorus _ (by rw [ht]; push_cast; rfl) hgcd)
  obtain ⟨Z, hAZ, R, hfar, hR, hside⟩ := exists_isTrack_beside hsep hQ b
  obtain ⟨V', ⟨u⟩⟩ := OrientedTangleDiagram.exists_union A.diagram Z.diagram
  obtain ⟨T, hT⟩ := hside u
  obtain ⟨P, hP⟩ := exists_isTrack_of_isotopicB (Equiv.refl _) (isotopicB_of_isMarking hU0 hm hJ)
  obtain ⟨T₁, hT₁⟩ := exists_isTrack_of_isotopicB ρ hρ
  obtain ⟨T₂, hT₂⟩ := exists_isTrack_of_isotopicB σ (hU.symm.trans hσ)
  obtain ⟨T₃, hT₃⟩ := exists_isTrack_of_isotopicB _ (Link.IsotopicB.of_eq hjoin)
  have hT₄ := (hT₃.stack hT₂).reverse.stack hT
  have hRP := hR.reverse.stack hP
  obtain ⟨hE₁, hE₂⟩ := isSaddleLike_of_window hW hs hE
  refine ⟨Z, V', u, hAZ, T₁.stack (E.stack ((T₃.stack T₂).reverse.stack T)), R.reverse.stack P,
    hfar, hE₂.reverse_stack_tracks hT₁ hT₄, hRP, fun u' h' hav I hI => ⟨?_, ?_⟩⟩
  · exact exists_snd_eq_zero_of_stack (exists_snd_eq_zero_of_stack
      (exists_snd_eq_zero_of_isTrack hT₁)
      (exists_snd_eq_zero_of_stack hE₁.meetsBottom (exists_snd_eq_zero_of_isTrack hT₄)))
      (exists_snd_eq_zero_of_stack (exists_snd_eq_zero_beside hav hbot)
        (exists_snd_eq_zero_of_isTrack (hI.stack hRP)))
  · have hS := (eulerCharacteristic_reverse_surface _).symm.trans
      (hE₂.reverse_stack_tracks hT₁ hT₄).eulerCharacteristic_eq
    obtain ⟨_, _, hIR⟩ := hI.stack hRP
    refine (LinkCobordism.eulerCharacteristic_surface_stack _ _).trans ((congrArg₂ (· + ·) hS
      ((LinkCobordism.eulerCharacteristic_surface_stack _ _).trans (congrArg₂ (· + ·)
        ((eulerCharacteristic_beside hav).trans hχ) (eulerCharacteristic_track hIR)))).trans ?_)
    push_cast
    ring

end FurtherProofs.ExoticSurfaces

end
