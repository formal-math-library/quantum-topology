/-
Quasi-isomorphisms of germs of vanishing cycles.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OpenPullback

/-!
# Quasi-isomorphisms on germs

A map between complexes of germs is a quasi-isomorphism if it is given by quasi-isomorphisms over
arbitrarily small neighbourhoods (`IsGerms.quasiIso`).  This applies to the pull back of vanishing
cycles (`quasiIso_stalk_pullback`).
-/

open CategoryTheory TopologicalSpace TopCat.Sheaf.Microlocal

noncomputable section

namespace FurtherTheory.LagrangianFloer

/-- The complex `A` consists of the germs of a family of complexes `C w`: every element of `A` comes
from an element of some `C w`, and an element whose germ is zero becomes zero for a smaller
index. -/
structure IsGerms {k : Type} [Ring k] {ι : Type} [SemilatticeInf ι]
    (C : ι → CochainComplex (ModuleCat.{0} k) ℤ) (r : ∀ v w, v ≤ w → (C w ⟶ C v))
    (A : CochainComplex (ModuleCat.{0} k) ℤ) (g : ∀ w, C w ⟶ A) : Prop where
  res_res : ∀ u v w huv hvw, r v w hvw ≫ r u v huv = r u w (huv.trans hvw)
  res_germ : ∀ v w h, r v w h ≫ g v = g w
  exists_germ_eq : ∀ n a, ∃ w c, (g w).f n c = a
  exists_res_eq_zero : ∀ n w c, (g w).f n c = 0 → ∃ v h, (r v w h).f n c = 0

section Germs

variable {k : Type} [Ring k] {ι ι' : Type} [SemilatticeInf ι] [SemilatticeInf ι']
  {C : ι → CochainComplex (ModuleCat.{0} k) ℤ} {r : ∀ v w, v ≤ w → (C w ⟶ C v)}
  {A : CochainComplex (ModuleCat.{0} k) ℤ} {g : ∀ w, C w ⟶ A}
  {C' : ι' → CochainComplex (ModuleCat.{0} k) ℤ} {r' : ∀ v w, v ≤ w → (C' w ⟶ C' v)}
  {B : CochainComplex (ModuleCat.{0} k) ℤ} {g' : ∀ w, C' w ⟶ B}

/-- Maps of complexes commute with the differentials. -/
theorem hom_d_apply {C D : CochainComplex (ModuleCat.{0} k) ℤ} (ψ : C ⟶ D) (a b : ℤ) (c : C.X a) :
    D.d a b (ψ.f a c) = ψ.f b (C.d a b c) :=
  ConcreteCategory.congr_hom (ψ.comm a b) c

/-- The value of a composite of maps of complexes. -/
theorem hom_comp_apply {C D D' : CochainComplex (ModuleCat.{0} k) ℤ} {φ : C ⟶ D} {ψ : D ⟶ D'}
    {χ : C ⟶ D'} (h : φ ≫ ψ = χ) (n : ℤ) (c : C.X n) : ψ.f n (φ.f n c) = χ.f n c :=
  ConcreteCategory.congr_hom (congrArg (HomologicalComplex.Hom.f · n) h) c

/-- Cocycles of germs are germs of cocycles. -/
theorem IsGerms.exists_cocycle (hA : IsGerms C r A g) (n : ℤ) (a : A.X n)
    (ha : A.d n (n + 1) a = 0) : ∃ w c, (C w).d n (n + 1) c = 0 ∧ (g w).f n c = a := by
  obtain ⟨w, c, rfl⟩ := hA.exists_germ_eq n a
  obtain ⟨v, h, hc⟩ := hA.exists_res_eq_zero (n + 1) w _
    ((hom_d_apply (g w) n (n + 1) c).symm.trans ha)
  exact ⟨v, (r v w h).f n c, (hom_d_apply _ _ _ _).trans hc, hom_comp_apply (hA.res_germ v w h) n c⟩

/-- **A map of complexes of germs is a quasi-isomorphism if it is given by quasi-isomorphisms for
arbitrarily small indices.** -/
theorem IsGerms.quasiIso (hA : IsGerms C r A g) (hB : IsGerms C' r' B g') (φ : A ⟶ B)
    (R : ι → ι' → Prop) (ψ : ∀ w w', R w w' → (C w ⟶ C' w'))
    (hR : ∀ w, ∃ w', ∀ v' ≤ w', R w v')
    (h : ∀ w w' hw, ψ w w' hw ≫ g' w' = g w ≫ φ)
    (hr : ∀ v w hvw v' hv hw, r v w hvw ≫ ψ v v' hv = ψ w v' hw)
    (hr' : ∀ w v' w' hvw hw hv, ψ w w' hw ≫ r' v' w' hvw = ψ w v' hv)
    (H : ∀ w w', ∃ v ≤ w, ∃ v' ≤ w', ∃ hv, QuasiIso (ψ v v' hv)) : QuasiIso φ := by
  have key : ∀ {C D : CochainComplex (ModuleCat.{0} k) ℤ} (ψ : C ⟶ D) (n : ℤ), QuasiIsoAt ψ n ↔
      (∀ w : D.X n, D.d n (n + 1) w = 0 → ∃ (z : C.X n) (y : D.X (n - 1)),
        C.d n (n + 1) z = 0 ∧ D.d (n - 1) n y = ψ.f n z - w) ∧
      ∀ (z : C.X n) (y : D.X (n - 1)), C.d n (n + 1) z = 0 → D.d (n - 1) n y = ψ.f n z →
        ∃ x : C.X (n - 1), C.d (n - 1) n x = z := fun ψ n => by
    rw [quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
      ShortComplex.quasiIso_iff_forall_cycle]
    rfl
  refine ⟨fun n => (key φ n).2 ⟨fun b hb => ?_, fun a b ha hb => ?_⟩⟩
  · obtain ⟨w', c, hc, rfl⟩ := hB.exists_cocycle n b hb
    obtain ⟨w, -⟩ := hA.exists_germ_eq n 0
    obtain ⟨v, -, v', hv', hv, hψ⟩ := H w w'
    obtain ⟨z, y, hz, hy⟩ := ((key (ψ v v' hv) n).1 (hψ.quasiIsoAt n)).1 ((r' v' w' hv').f n c)
      (by rw [hom_d_apply, hc, map_zero])
    refine ⟨(g v).f n z, (g' v').f (n - 1) y, by rw [hom_d_apply, hz, map_zero], ?_⟩
    rw [hom_d_apply, hy, map_sub, hom_comp_apply (hB.res_germ v' w' hv'),
      hom_comp_apply (h v v' hv)]
    exact congrArg (· - _) (hom_comp_apply rfl n z).symm
  · obtain ⟨w, c, hc, rfl⟩ := hA.exists_cocycle n a ha
    obtain ⟨w', y, rfl⟩ := hB.exists_germ_eq (n - 1) b
    obtain ⟨t, ht⟩ := hR w
    have ht' : R w (w' ⊓ t) := ht _ inf_le_right
    obtain ⟨u, hu, hy⟩ := hB.exists_res_eq_zero n (w' ⊓ t)
      ((r' (w' ⊓ t) w' inf_le_left).f n ((C' w').d (n - 1) n y) - (ψ w (w' ⊓ t) ht').f n c) (by
        rw [map_sub, hom_comp_apply (hB.res_germ _ _ _), ← hom_d_apply, hb,
          hom_comp_apply (h w _ ht'), hom_comp_apply rfl, sub_self])
    obtain ⟨v, hvw, v', hv', hv, hψ⟩ := H w u
    obtain ⟨x, hx⟩ := ((key (ψ v v' hv) n).1 (hψ.quasiIsoAt n)).2 ((r v w hvw).f n c)
      ((r' v' w' (hv'.trans (hu.trans inf_le_left))).f (n - 1) y)
      (by rw [hom_d_apply, hc, map_zero]) (by
        rw [hom_d_apply,
          hom_comp_apply (hr v w hvw v' hv (ht _ (hv'.trans (hu.trans inf_le_right)))),
          ← hom_comp_apply (hr' w v' (w' ⊓ t) (hv'.trans hu) ht' _),
          ← hom_comp_apply (hB.res_res v' u (w' ⊓ t) hv' hu),
          ← sub_eq_zero.1 ((map_sub _ _ _).symm.trans hy),
          hom_comp_apply (hB.res_res _ _ _ _ _), hom_comp_apply (hB.res_res _ _ _ _ _)])
    exact ⟨(g v).f (n - 1) x, by rw [hom_d_apply, hx, hom_comp_apply (hA.res_germ v w hvw)]⟩

end Germs

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology.SkeinFloer (stalkComplexMap oddConeNat oddConeNat_comp cochainPresheaf)

section Restriction

variable (k : Type) [Field k] {U : TopCat.{0}} (f : U → ℂ) {q : Over U} (τ : q ⟶ q)

/-- Restrictions of cones compose. -/
theorem coneRes_coneRes {V V' W : Opens U} (h : V ≤ W) (h' : V' ≤ V) :
    coneRes k f τ h ≫ coneRes k f τ h' = coneRes k f τ (h'.trans h) := by
  refine (oddConeNat_comp _ _ _ _).trans (congrArg (oddConeNat _ _) ?_)
  ext o n : 3
  exact (((cochainPresheaf k U).obj o).X n).map_comp (homOfLE h).op (homOfLE h').op |>.symm

/-- The germs of vanishing cycles are the germs of cones of odd cochains. -/
theorem isGerms_coneGerm {P : TopCat.{0}} (i : P ⟶ U) (x : P) :
    IsGerms (fun W : OpenNhds (i x) => coneOver k f τ W.1) (fun _ _ h => coneRes k f τ h)
      (((moduleStalk k x).mapHomologicalComplex _).obj (oddVanishingCycles k f i q τ))
      fun W => coneGerm k f i τ W.1 W.2 where
  res_res _ _ _ h h' := coneRes_coneRes k f τ h' h
  res_germ V _ h := coneRes_coneGerm k f τ i h V.2
  exists_germ_eq n a :=
    have ⟨W, hW, c, hc⟩ := exists_coneGerm_eq k f i τ n x a
    ⟨⟨W, hW⟩, c, hc⟩
  exists_res_eq_zero n W c hc :=
    have ⟨V, hV, hx, h⟩ := exists_coneRes_eq_zero k f τ i W.2 n c hc
    ⟨⟨V, hx⟩, hV, h⟩

end Restriction

variable {k : Type} [Field k] {U P U' P' : TopCat.{0}} {f : U → ℂ} {f' : U' → ℂ} {i : P ⟶ U}
  {i' : P' ⟶ U'} {j : P' ⟶ P} {G : U' ⟶ U} (h : j ≫ i = i' ≫ G) (hf : ∀ u, f' u = f (G u))
  {q : Over U} {τ : q ⟶ q} {q' : Over U'} {τ' : q' ⟶ q'}
  (m : (Over.map G).obj q' ⟶ q) (hm : (Over.map G).map τ' ≫ m = m ≫ τ)

/-- Pull back of vanishing cycles is a quasi-isomorphism on germs if pull back of cones of odd
cochains is one over arbitrarily small open sets. -/
theorem quasiIso_stalk_pullback (x : P')
    (H : ∀ W : Opens U, i (j x) ∈ W → ∀ W' : Opens U', i' x ∈ W' → ∃ V ≤ W, ∃ V' ≤ W',
      i (j x) ∈ V ∧ i' x ∈ V' ∧ ∃ hV : Set.MapsTo G V' V,
        QuasiIso (logConePullback k (τ := τ) (τ' := τ') hV m hm hf)) :
    QuasiIso (stalkComplexMap k j (oddVanishingCyclesPullback k h hf m hm) x) := by
  have hx : i (j x) = G (i' x) := ConcreteCategory.congr_hom h x
  refine (isGerms_coneGerm k f τ i (j x)).quasiIso (isGerms_coneGerm k f' τ' i' x) _
    (fun W W' => Set.MapsTo G W'.1 W.1) (fun W W' hW => logConePullback k hW m hm hf)
    (fun W => ⟨⟨(Opens.map G).obj W.1, (congrArg (· ∈ W.1) hx).mp W.2⟩, fun _ h => h⟩)
    (fun W W' hW => (coneGerm_pullback k hW m hm h hf W.2 W'.2).symm)
    (fun _ _ h _ hV hW => coneRes_conePullback m hm hf h hV hW)
    (fun _ _ _ h hW hV => conePullback_coneRes m hm hf h hW hV) fun W W' => ?_
  obtain ⟨V, hV, V', hV', hxV, hxV', h, hq⟩ := H W.1 W.2 W'.1 W'.2
  exact ⟨⟨V, hxV⟩, hV, ⟨V', hxV'⟩, hV', h, hq⟩

end FurtherTheory.LagrangianFloer

end
