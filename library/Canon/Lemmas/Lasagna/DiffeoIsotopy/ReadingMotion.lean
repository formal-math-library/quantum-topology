/-
The values of diffeomorphisms of the sphere on views of links.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.TurnLoops
import Canon.Lemmas.Lasagna.DiffeoIsotopy.View

/-!
# Motions that read a diffeomorphism

A motion from the identity to a diffeomorphism read in space from a pole carries the view of a
link from that pole to the view of its image from the image pole.  When full turns are forgotten
its value depends only on the diffeomorphism and the pole; these values compose, commute with
changes of parameters and vary naturally with the pole and the diffeomorphism.

## Main definitions and results

* `Lasagna.SpaceMotion.ofSpaceMap`, `Lasagna.ReadingMotion`, `Lasagna.ReadingMotion.value`;
* `Lasagna.ReadingMotion.value_eq`, `Lasagna.ReadingMotion.value_trans`;
* `Lasagna.ReadingMotion.value_square`, `Lasagna.ReadingMotion.atRest_comp_value`.
-/

open scoped Manifold ContDiff
open Metric Knot CategoryTheory

noncomputable section

namespace Lasagna

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {n : ℕ}

/-- The motion by diffeomorphisms read in space from moving poles. -/
def SpaceMotion.ofSpaceMap {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : ContMDiff ((𝓘(ℝ, P)).prod (𝓡 3)) (𝓡 3) ∞
      fun x : P × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g x.1 x.2)
    {γ δ : P → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ p, g p (turnedPole (γ p)) = turnedPole (δ p)) : SpaceMotion P where
  toFun p := spaceMap (g p) (γ p) (δ p)
  contDiff' := contDiff_spaceMap_family hg hγ h
  injective' p := injective_spaceMap (h p)
  fderiv_injective' p := injective_fderiv_spaceMap (h p)

/-- A motion from the identity to a diffeomorphism read in space from the turned pole of `c`,
which it carries to that of `d`. -/
structure ReadingMotion (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (c d : EuclideanSpace ℝ (Fin 3)) where
  /-- The motion. -/
  motion : SpaceMotion ℝ
  /-- It starts at the identity. -/
  start : ∀ x, motion.toFun 0 x = x
  /-- It ends at the map read from `g`. -/
  finish : ∀ x, motion.toFun 1 x = spaceMap g c d x
  /-- The pole goes to the pole. -/
  carries : g (turnedPole c) = turnedPole d

variable {g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
  sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {c d e : EuclideanSpace ℝ (Fin 3)}
  {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {M M' N N' N'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- An orientation-preserving diffeomorphism is read by a motion from every pole whose image is
not the south pole. -/
theorem nonempty_readingMotion
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hgc : g (turnedPole c) = turnedPole d) : Nonempty (ReadingMotion g c d) := by
  obtain ⟨G, h0, h1⟩ := exists_motion_spaceMap hg hgc
  exact ⟨⟨G, h0, h1, hgc⟩⟩

/-- Mapping by the identity changes no link. -/
theorem mapDiffeo_refl (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    L.mapDiffeo (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) = L :=
  Link.ext fun _ _ => rfl

/-- Mapping by a composite maps twice. -/
theorem mapDiffeo_trans (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    L.mapDiffeo (g.trans g') = (L.mapDiffeo g).mapDiffeo g' :=
  Link.ext fun _ _ => rfl

namespace ReadingMotion

variable (R : ReadingMotion g c d)

/-- The motion ends at the view of the image. -/
theorem move_finish (hM : IsView L c M) (hN : IsView (L.mapDiffeo g) d N) :
    R.motion.move M 1 = N :=
  IsView.unique (toSphere_spaceMap R.carries hM fun i t => R.finish (M i t)) hN

variable {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n C)

/-- The value of a reading motion on a view. -/
def value (hM : IsView L c M) (hN : IsView (L.mapDiffeo g) d N) : Ψ.obj M ⟶ Ψ.obj N :=
  Ψ.segTo (R.motion.isLinkFamily_move M) 0 1 (R.motion.move_eq_self M R.start)
    (R.move_finish hM hN)

/-- The motion that rests reads the identity. -/
def refl (c : EuclideanSpace ℝ (Fin 3)) :
    ReadingMotion (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) c c where
  motion := SpaceMotion.linear (fun _ => ContinuousLinearMap.id ℝ _) contDiff_const
    fun _ => Function.injective_id
  start _ := rfl
  finish x := (spaceMap_refl c x).symm
  carries := rfl

theorem value_refl (hM : IsView L c M)
    (hN : IsView (L.mapDiffeo (Diffeomorph.refl (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)) c M) :
    (refl c).value Ψ hM hN = 𝟙 (Ψ.obj M) :=
  Ψ.segTo_const ((refl c).motion.isLinkFamily_move M)
    (fun p => (refl c).motion.move_eq_self M (p := p) fun _ => rfl) 0 1

/-- A reading motion slowed at both ends. -/
def slow : ReadingMotion g c d where
  motion := R.motion.reparam Link.Isotopy.profile Link.Isotopy.contDiff_profile
  start x := by
    show R.motion.toFun (Link.Isotopy.profile 0) x = x
    rw [Link.Isotopy.profile_of_le (by norm_num), R.start]
  finish x := by
    show R.motion.toFun (Link.Isotopy.profile 1) x = _
    rw [Link.Isotopy.profile_of_ge (by norm_num), R.finish]
  carries := R.carries

/-- The map read by a motion, as a motion that does not move. -/
def finishMotion : SpaceMotion ℝ :=
  SpaceMotion.ofSpaceMap (g := fun _ : ℝ => g) (g.contMDiff.comp contMDiff_snd) contDiff_const
    fun _ => R.carries

/-- One motion and then the next, after the map that the first reads. -/
def transMotion (R' : ReadingMotion g' d e) : SpaceMotion (ℝ × ℝ) :=
  (R.motion.reparam (Prod.snd : ℝ × ℝ → ℝ) contDiff_snd).concat
    ((R'.motion.comp R.finishMotion).reparam (fun q : ℝ × ℝ => (q.2, (0 : ℝ)))
      (contDiff_snd.prodMk contDiff_const)) fun _ x => by
        show R.motion.toFun 1 x = R'.motion.toFun 0 (spaceMap g c d x)
        rw [R'.start, R.finish]

theorem transMotion_of_le (R' : ReadingMotion g' d e) {t : ℝ} (ht : t ≤ 1 / 2)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (R.transMotion R').toFun (0, t) x = R.motion.toFun (Link.Isotopy.profile (2 * t)) x :=
  SpaceMotion.concat_of_le _ _ _ ht x

theorem transMotion_of_ge (R' : ReadingMotion g' d e) {t : ℝ} (ht : 1 / 2 ≤ t)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (R.transMotion R').toFun (0, t) x =
      R'.motion.toFun (Link.Isotopy.profile (2 * t - 1)) (spaceMap g c d x) :=
  SpaceMotion.concat_of_ge _ _ _ ht x

/-- The motion that reads the composite. -/
def trans (R' : ReadingMotion g' d e) : ReadingMotion (g.trans g') c e where
  motion := (R.transMotion R').reparam (fun t => (0, t)) (contDiff_const.prodMk contDiff_id)
  start x := by
    show (R.transMotion R').toFun (0, 0) x = x
    rw [R.transMotion_of_le R' (by norm_num), Link.Isotopy.profile_of_le (by norm_num), R.start]
  finish x := by
    show (R.transMotion R').toFun (0, 1) x = _
    rw [R.transMotion_of_ge R' (by norm_num), Link.Isotopy.profile_of_ge (by norm_num),
      spaceMap_trans R.carries R'.carries, R'.finish]
  carries := (congrArg g' R.carries).trans R'.carries

variable {Ψ} (hT : ForgetsTurns Ψ)

include hT

/-- **All reading motions of one map have one value.** -/
theorem value_eq (R' : ReadingMotion g c d) (hM : IsView L c M)
    (hN : IsView (L.mapDiffeo g) d N) : R.value Ψ hM hN = R'.value Ψ hM hN :=
  segTo_motion_eq hT M R.motion R'.motion R.start R'.start
    (fun x => (R.finish x).trans (R'.finish x).symm) _ _

/-- **The values compose.** -/
theorem value_trans (R' : ReadingMotion g' d e) (hM : IsView L c M)
    (hN : IsView (L.mapDiffeo g) d N) (hN' : IsView ((L.mapDiffeo g).mapDiffeo g') e N')
    (hN'' : IsView (L.mapDiffeo (g.trans g')) e N') :
    R.value Ψ hM hN ≫ R'.value Ψ hN hN' = (R.trans R').value Ψ hM hN'' := by
  set G := (R.trans R').motion with hG
  have hhalf : ∀ s ∈ Set.Icc (0 : ℝ) 1, G.move M (s / 2) = R.slow.motion.move M s :=
    fun s hs => SpaceMotion.move_congr _ _ M fun x => by
      show (R.transMotion R').toFun (0, s / 2) x = R.motion.toFun (Link.Isotopy.profile s) x
      rw [R.transMotion_of_le R' (show s / 2 ≤ 1 / 2 by linarith [hs.2]),
        mul_div_cancel₀ s two_ne_zero]
  have hsecond : ∀ s ∈ Set.Icc (0 : ℝ) 1, G.move M ((1 + s) / 2) = R'.slow.motion.move N s :=
    fun s hs => Link.ext fun i t => by
      show (R.transMotion R').toFun (0, (1 + s) / 2) (M i t) =
        R'.motion.toFun (Link.Isotopy.profile s) (N i t)
      rw [R.transMotion_of_ge R' (show 1 / 2 ≤ (1 + s) / 2 by linarith [hs.1]),
        ← R.move_finish hM hN, SpaceMotion.move_apply, R.finish,
        show 2 * ((1 + s) / 2) - 1 = s by ring]
  have hmid : G.move M (1 / 2) = N :=
    (hhalf 1 ⟨zero_le_one, le_rfl⟩).trans (R.slow.move_finish hM hN)
  rw [R.value_eq hT R.slow, R'.value_eq hT R'.slow, value, value, value,
    ← Ψ.segTo_comp (G.isLinkFamily_move M) (G.move_eq_self M (R.trans R').start) hmid
      ((R.trans R').move_finish hM hN'')]
  congr 1
  · exact Ψ.segTo_congr_Icc _ _ (fun s hs => by
      simpa [smul_eq_mul, div_eq_mul_inv] using (hhalf s hs).symm) _ _ _ _
  · exact Ψ.segTo_congr_Icc _ _ (fun s hs => by
      rw [show (1 / 2 : ℝ) + s • (1 - 1 / 2) = (1 + s) / 2 by rw [smul_eq_mul]; ring,
        hsecond s hs]
      simp) _ _ _ _

/-- **The values vary naturally with the pole and the diffeomorphism.** -/
theorem value_square
    {g : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g x.1 x.2)
    {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ u, g u (turnedPole (γ u)) = turnedPole (δ u))
    {A B : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hA : Link.IsLinkFamily A)
    (hB : Link.IsLinkFamily B) (va : ∀ u, IsView L (γ u) (A u))
    (vb : ∀ u, IsView (L.mapDiffeo (g u)) (δ u) (B u)) (R₀ : ReadingMotion (g 0) (γ 0) (δ 0))
    (R₁ : ReadingMotion (g 1) (γ 1) (δ 1)) :
    R₀.value Ψ (va 0) (vb 0) ≫ Ψ.segTo hB 0 1 rfl rfl =
      Ψ.segTo hA 0 1 rfl rfl ≫ R₁.value Ψ (va 1) (vb 1) := by
  have hm : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 * q.2 := contDiff_fst.mul contDiff_snd
  let F : SpaceMotion (ℝ × ℝ) := SpaceMotion.ofSpaceMap (g := fun q : ℝ × ℝ => g (q.1 * q.2))
    (hg.comp (f := fun x : (ℝ × ℝ) × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x.1.1 * x.1.2, x.2)) ((hm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (hγ.comp hm) fun q => h _
  let K := (R₀.motion.reparam (Prod.snd : ℝ × ℝ → ℝ) contDiff_snd).concat F fun p x => by
    show R₀.motion.toFun 1 x = spaceMap (g (p * 0)) (γ (p * 0)) (δ (p * 0)) x
    rw [mul_zero, R₀.finish]
  have h0 : ∀ p x, K.toFun (p, 0) x = x := fun p x => by
    rw [SpaceMotion.concat_zero]
    exact R₀.start x
  have h1 : ∀ p x, K.toFun (p, 1) x = spaceMap (g p) (γ p) (δ p) x := fun p x => by
    rw [SpaceMotion.concat_one]
    show spaceMap (g (p * 1)) (γ (p * 1)) (δ (p * 1)) x = _
    rw [mul_one]
  let side : ∀ p, ReadingMotion (g p) (γ p) (δ p) := fun p =>
    ⟨K.reparam (fun t => (p, t)) (contDiff_const.prodMk contDiff_id), h0 p, h1 p, h p⟩
  let Q : ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := fun q => K.move (A q.1) q
  have hQ : Link.IsLinkFamily Q := K.isLinkFamily_move_family (hA.comp contDiff_fst)
  have q0 : ∀ p, Q (p, 0) = A p := fun p => K.move_eq_self _ (h0 p)
  have q1 : ∀ p, Q (p, 1) = B p := fun p =>
    IsView.unique (toSphere_spaceMap (h p) (va p) fun i t => h1 p (A p i t)) (vb p)
  have eside : ∀ p, (side p).value Ψ (va p) (vb p) = Ψ.segTo hQ (p, 0) (p, 1) (q0 p) (q1 p) :=
    fun p => Ψ.segTo_congr_Icc _ hQ (fun s _ => Link.ext fun i t => by
      show K.toFun (p, 0 + s • ((1 : ℝ) - 0)) (A p i t) =
        K.toFun ((p, (0 : ℝ)) + s • ((p, (1 : ℝ)) - (p, 0)))
          (A ((p, (0 : ℝ)) + s • ((p, (1 : ℝ)) - (p, 0))).1 i t)
      simp) _ _ _ _
  rw [R₀.value_eq hT (side 0), R₁.value_eq hT (side 1), eside, eside,
    Ψ.segTo_congr hB hQ (a' := ((0 : ℝ), (1 : ℝ))) (b' := (1, 1))
      (fun s => by simpa using (q1 s).symm) rfl rfl (q1 0) (q1 1),
    Ψ.segTo_congr hA hQ (a' := ((0 : ℝ), (0 : ℝ))) (b' := (1, 0))
      (fun s => by simpa using (q0 s).symm) rfl rfl (q0 0) (q0 1),
    Ψ.segTo_comp, Ψ.segTo_comp]

omit hT in
/-- The values commute with changes of parameters. -/
theorem atRest_comp_value (hM : IsView L c M) (hN : IsView (L.mapDiffeo g) d N)
    (hM' : IsView L' c M') (hN' : IsView (L'.mapDiffeo g) d N')
    (h : M'.IsReparametrization M) (h' : N'.IsReparametrization N) :
    Ψ.map (Link.Isotopy.atRest h) ≫ R.value Ψ hM' hN' =
      R.value Ψ hM hN ≫ Ψ.map (Link.Isotopy.atRest h') :=
  (Ψ.segTo_comp_map_atRest _ _ _ _ _ _ h h'
    fun p _ _ _ _ e => congrArg (R.motion.toFun p) e).symm

end ReadingMotion

end Lasagna

end
