/-
The signature of the link without components.
-/
import Canon.Knot.Signature
import Canon.Lemmas.Covering.Separation
import Canon.Lemmas.Knot.EmptyLinkDeterminant
import Canon.Lemmas.Knot.Signature.DisjointSurfaces

/-!
# The signature of the link without components

The Seifert surfaces of the link of `ℝ³` without components are the closed connected surfaces.
Such a surface cuts space into two sides.  A loop on one side links the surface like a loop of the
surface pushed to this side whose push to the other side does not link the surface at all.  So the
Seifert form `S` of the surface admits `Y` with `S Y = S` and `Sᵀ Y = 0`, and `S + Sᵀ` has
signature zero.

## Main results

* `FurtherTheorems.GordonLitherland.exists_projection_of_closed`: the matrix `Y`.
* `FurtherTheorems.GordonLitherland.isSignature_iff_of_empty`: the signature is zero.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Knot

noncomputable section

namespace FurtherTheorems.GordonLitherland

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The Seifert form of a closed surface.**  Let `S` be the matrix of the linking numbers of
closed curves of a closed connected surface `F`, whose classes form a basis of the first homology,
with their push-offs along the unit normal field `ν`.  There is a matrix `Y` with `S Y = S` and
`Sᵀ Y = 0`. -/
theorem exists_projection_of_closed (hF : IsCompact F) [PathConnectedSpace F]
    (hint : ∀ p ∈ F, IsSurfaceAt F p) (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {x₀ : F} {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
      b i = Additive.ofMul (Abelianization.of γ))
    {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OfCurves ν
      (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S) :
    ∃ Y : Matrix (Fin r) (Fin r) ℤ, S * Y = S ∧ Sᵀ * Y = 0 := by
  classical
  choose γ hrep hγb using hb
  have hedge : ∀ p ∈ (∅ : Set (EuclideanSpace ℝ (Fin 3))), IsSurfaceWithEdgeAt F ∅ p :=
    fun p hp => absurd hp (notMem_empty p)
  have hint' : ∀ p ∈ F \ (∅ : Set (EuclideanSpace ℝ (Fin 3))), IsSurfaceAt F p :=
    fun p hp => hint p hp.1
  -- the curves of the basis and their push-offs by a small `ε₀`
  let c : Fin r → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t => (a i (Circle.exp t) : _)
  have hc1 : ∀ i, ContDiff ℝ 1 (c i) := fun i => (hsm i).of_le (by simp)
  have hcp : ∀ i, Function.Periodic (c i) (2 * Real.pi) := fun i t => by
    simp only [c, Circle.periodic_exp t]
  have hcF : ∀ i t, c i t ∈ F := fun i t => (a i (Circle.exp t)).2
  obtain ⟨ε₁, hε₁, hcol⟩ := exists_pos_forall_sub_smul_ne_add_smul hF hint' hedge
    hν.continuous.continuousOn hunit ho
  obtain ⟨ε₀, ⟨hSp, hSm⟩, hε₀, hε₀₁⟩ := ((hS.and
    (eventually_curveLinkingNumber_sub_smul hF hint' hedge hν hunit ho hsm hcp hcF hS)).and
      (Ioo_mem_nhdsGT hε₁)).exists
  have hoffp : ∀ s : ℝ, 0 < s → s ≤ ε₀ → ∀ p ∈ F, p + s • ν p ∉ F := fun s hs hs' p hp hmem => by
    have := hcol s hs (hs'.trans_lt hε₀₁) 0 ⟨le_rfl, zero_le_one⟩ (p + s • ν p) hmem p hp
    simp at this
  have hoffm : ∀ s : ℝ, 0 < s → s ≤ ε₀ → ∀ p ∈ F, p - s • ν p ∉ F := fun s hs hs' p hp hmem => by
    have := hcol s hs (hs'.trans_lt hε₀₁) 1 ⟨zero_le_one, le_rfl⟩ p hp (p - s • ν p) hmem
    simp at this
  -- the collar and its two ends
  obtain ⟨Φ, hΦ, hΦ0, hΦp, hΦm⟩ := exists_bicollar_real_of_closed hint hν hunit ho hε₀
  have hoff : ∀ (p : F) (t : ℝ), Φ (p, t) ∈ F ↔ t = 0 := fun p t =>
    ⟨fun hmem => (congrArg Prod.snd (hΦ.injective (hΦ0 ⟨_, hmem⟩))).symm,
      fun ht => by rw [ht, hΦ0]; exact p.2⟩
  have hcut : Fᶜᶜ = Φ '' {z : ↥F × ℝ | z.2 = 0} := by
    rw [compl_compl]
    refine Subset.antisymm (fun x hx => ⟨(⟨x, hx⟩, 0), rfl, hΦ0 _⟩) ?_
    rintro _ ⟨⟨p, t⟩, ht, rfl⟩
    exact (hoff p t).2 ht
  let ip : C(↥F, ↥Fᶜ) := ⟨fun p => ⟨Φ (p, 1), fun h => one_ne_zero ((hoff p 1).1 h)⟩,
    (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let im : C(↥F, ↥Fᶜ) := ⟨fun p => ⟨Φ (p, -1), fun h => by simpa using (hoff p (-1)).1 h⟩,
    (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  -- the two sides of the surface
  have : Nonempty (↥F × ℝ) := ⟨(x₀, 0)⟩
  let e := hΦ.toOpenPartialHomeomorph
  have he : ∀ z, e.symm (Φ z) = z := fun z => e.left_inv (mem_univ z)
  obtain ⟨side, hside, hside1, hside2⟩ := Separation.exists_side_function
    (c := fun x => (e.symm x).2) hF.isClosed hΦ.isOpen_range
    (fun x hx => ⟨(⟨x, hx⟩, 0), hΦ0 _⟩) (isPathConnected_range hΦ.continuous)
    (continuous_snd.comp_continuousOn (hΦ.toOpenPartialHomeomorph_target ▸ e.continuousOn_symm)) (by
      rintro _ ⟨⟨p, t⟩, rfl⟩
      rw [he, hoff])
  have hsip : ∀ p, side (ip p) = 1 := fun p =>
    hside1 _ ⟨(p, 1), rfl⟩ (by show 0 < (e.symm (Φ (p, 1))).2; rw [he]; exact one_pos)
  have hsim : ∀ p, side (im p) = -1 := fun p =>
    hside2 _ ⟨(p, -1), rfl⟩ (by show (e.symm (Φ (p, -1))).2 < 0; rw [he]; norm_num)
  have hsconst : ∀ {u u' : ↥Fᶜ}, Path u u' → side u = side u' := fun {u u'} p => by
    have h : IsLocallyConstant fun t => side (p t) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
        (continuous_subtype_val.comp p.continuous).continuousAt.eventually (hside _ (p t).2)
    simpa using h.apply_eq_of_preconnectedSpace 0 1
  -- the linking vectors of the loops off the surface
  let lkv : ∀ u : ↥Fᶜ, FundamentalGroup ↥Fᶜ u →* Multiplicative (Fin r → ℤ) := fun u =>
    MonoidHom.mk' (fun w => Multiplicative.ofAdd fun i => Multiplicative.toAdd
      (linkingHom (hc1 i) (hcp i) (complToCompl (hcF i) u)
        (FundamentalGroup.map (complToCompl (hcF i)) u w))) fun w w' => by
        rw [← ofAdd_add]
        refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
        rw [map_mul, map_mul, toAdd_mul, Pi.add_apply]
  have hlkv : ∀ {u u' : ↥Fᶜ} (p : Path u u') (w : FundamentalGroup ↥Fᶜ u),
      lkv u' (FundamentalGroup.fundamentalGroupMulEquivOfPath p w) = lkv u w := fun p w => by
    refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, linkingHom_mulEquivOfPath]
  -- their values on the two push-offs of a loop of the surface
  let z : FundamentalGroup F x₀ → Fin r → ℤ := fun g j => b.repr (Additive.ofMul
    (Abelianization.of (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x₀) g))) j
  have hz : ∀ j, z (γ j) = Pi.single j 1 := fun j => by
    have h : Abelianization.of (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x₀)
        (γ j)) = Abelianization.of (γ j) := FundamentalGroup.RepresentsLoop.map_eq (ℓ := a j)
      Abelianization.of ((FundamentalGroup.representsLoop_mulEquivOfPath_iff _).2 (hrep j)) (hrep j)
    funext k
    simp only [z, h]
    rw [← hγb j, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    simp only [eq_comm]
  have hpush : ∀ (k : C(↥F, ↥Fᶜ)) (T : Set ℝ) (ε : ℝ), Convex ℝ T → ε ∈ T →
      (∀ t ∈ T, ∀ p ∈ F, p + t • ν p ∉ F) →
      (∀ p : F, ∃ t ∈ T, (k p : EuclideanSpace ℝ (Fin 3)) = p + t • ν p) →
      ∀ g i, Multiplicative.toAdd (lkv (k x₀) (FundamentalGroup.map k x₀ g)) i =
        ∑ j, z g j * curveLinkingNumber (c i) (fun t => c j t + ε • ν (c j t)) := by
    intro k T ε hT hε hoffT hk g i
    have hoffc : ∀ t ∈ T, ∀ p ∈ F, p + t • ν p ∉ range (c i) := fun t ht p hp ⟨u, hu⟩ =>
      hoffT t ht p hp (hu ▸ hcF i u)
    let P : C(↥F, ↥(range (c i))ᶜ) :=
      ⟨fun p => ⟨(p : EuclideanSpace ℝ (Fin 3)) + ε • ν p, hoffc ε hε p p.2⟩,
        Continuous.subtype_mk (by have := hν.continuous; fun_prop) _⟩
    have h1 : linkingHom (hc1 i) (hcp i) (complToCompl (hcF i) (k x₀)) (FundamentalGroup.map
          (complToCompl (hcF i)) (k x₀) (FundamentalGroup.map k x₀ g)) =
        linkingHom (hc1 i) (hcp i) (P x₀) (FundamentalGroup.map P x₀ g) := by
      rw [← linkingHom_map_eq_of_segment (hc1 i) (hcp i) ((complToCompl (hcF i)).comp k) P ?_ x₀ g]
      · induction g using Quotient.inductionOn with
        | _ p => rfl
      · intro p t ht
        obtain ⟨s, hs, he⟩ := hk p
        have e1 : (1 - t) • (((complToCompl (hcF i)).comp k) p : EuclideanSpace ℝ (Fin 3)) +
            t • (P p : EuclideanSpace ℝ (Fin 3)) =
              (p : EuclideanSpace ℝ (Fin 3)) + ((1 - t) • s + t • ε) • ν p := by
          show (1 - t) • (k p : EuclideanSpace ℝ (Fin 3)) +
            t • ((p : EuclideanSpace ℝ (Fin 3)) + ε • ν p) = _
          rw [he, smul_eq_mul, smul_eq_mul]
          module
        rw [e1]
        exact hoffc _ (hT hs hε (by linarith [ht.2]) ht.1 (by ring)) p p.2
    exact (congrArg Multiplicative.toAdd h1).trans
      (linkingHom_map_push_eq_sum hν (hc1 i) (hcp i) a hsm γ hrep b hγb ε P (fun _ => rfl) x₀
        (Path.refl x₀) g)
  have hvalp : ∀ g, lkv (ip x₀) (FundamentalGroup.map ip x₀ g) =
      Multiplicative.ofAdd (S *ᵥ z g) := fun g => by
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    rw [hpush ip (Ioc 0 ε₀) ε₀ (convex_Ioc _ _) ⟨hε₀, le_rfl⟩
      (fun t ht p hp => hoffp t ht.1 ht.2 p hp)
      fun p => (hΦp p).imp fun t ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩]
    exact Finset.sum_congr rfl fun j _ =>
      (mul_comm _ _).trans (congrArg (· * z g j) (hSp i j).symm)
  have hvalm : ∀ g, lkv (im x₀) (FundamentalGroup.map im x₀ g) =
      Multiplicative.ofAdd (Sᵀ *ᵥ z g) := fun g => by
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    rw [hpush im (Ico (-ε₀) 0) (-ε₀) (convex_Ico _ _) ⟨le_rfl, by linarith⟩
      (fun t ht p hp => by
        simpa using hoffm (-t) (by linarith [ht.2]) (by linarith [ht.1]) p hp)
      fun p => by
        obtain ⟨t, h0, h1, he⟩ := hΦm p
        exact ⟨-t, ⟨by linarith, by linarith⟩, by rw [neg_smul, ← sub_eq_add_neg]; exact he⟩]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [neg_smul, ← sub_eq_add_neg]
    exact (mul_comm _ _).trans (congrArg (· * z g j) (hSm i j).symm)
  -- on the two sides the linking vectors are read in two factors, modulo the loops of the surface
  let φ : (Fin r → ℤ) →+ (Fin r → ℤ) × (Fin r → ℤ) :=
    AddMonoidHom.mk' (fun v => (S *ᵥ v, Sᵀ *ᵥ v)) fun v v' => by simp [Matrix.mulVec_add]
  let π := QuotientAddGroup.mk' φ.range
  let inp : Multiplicative (Fin r → ℤ) →* Multiplicative (_ ⧸ φ.range) :=
    AddMonoidHom.toMultiplicative (π.comp (AddMonoidHom.inl _ _))
  let inm : Multiplicative (Fin r → ℤ) →* Multiplicative (_ ⧸ φ.range) :=
    AddMonoidHom.toMultiplicative (π.comp (AddMonoidHom.inr _ _))
  let f : ∀ u : ↥Fᶜ, FundamentalGroup ↥Fᶜ u →* Multiplicative (_ ⧸ φ.range) := fun u =>
    if side u = 1 then inp.comp (lkv u) else inm.comp (lkv u)
  have hfip : f (ip x₀) = inp.comp (lkv (ip x₀)) := if_pos (hsip x₀)
  have hfim : f (im x₀) = inm.comp (lkv (im x₀)) := if_neg (by rw [hsim x₀]; decide)
  have hf : ∀ {u u' : ↥Fᶜ} (p : Path u u') (w : FundamentalGroup ↥Fᶜ u),
      f u' (FundamentalGroup.fundamentalGroupMulEquivOfPath p w) = f u w := fun {u u'} p w => by
    simp only [f, ← hsconst p]
    split_ifs <;> simp only [MonoidHom.comp_apply, hlkv]
  have hone := VanKampen.family_eq_one_of_collar hΦ hF.isClosed.isOpen_compl hcut f hf ip im
    (fun _ => rfl) (fun _ => rfl) x₀ (fun g => by
      rw [hfip, hfim, MonoidHom.comp_apply, MonoidHom.comp_apply, hvalp, hvalm]
      refine congrArg Multiplicative.ofAdd ((map_add π _ _).symm.trans
        ((QuotientAddGroup.eq_zero_iff _).2 ⟨z g, ?_⟩))
      simp [φ]) (ip x₀)
  -- the push-offs of the curves of the basis
  have hcolumn : ∀ j, ∃ v : Fin r → ℤ, S *ᵥ v = S *ᵥ Pi.single j 1 ∧ Sᵀ *ᵥ v = 0 := fun j => by
    have h := hone (FundamentalGroup.map ip x₀ (γ j))
    rw [hfip, MonoidHom.comp_apply, hvalp, hz] at h
    obtain ⟨v, hv⟩ := (QuotientAddGroup.eq_zero_iff _).1 (congrArg Multiplicative.toAdd h)
    exact ⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩
  choose v hv hv' using hcolumn
  refine ⟨Matrix.of fun k j => v j k, ?_, ?_⟩ <;> ext i j
  · refine (congrFun (hv j) i).trans ?_
    rw [Matrix.mulVec_single_one]
    rfl
  · exact congrFun (hv' j) i

/-- **The signature of the link without components** is zero. -/
theorem isSignature_iff_of_empty (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) {s : ℤ} :
    IsSignature L s ↔ s = 0 := by
  have key : ∀ {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}, IsSeifertMatrix L A →
      IsSignature.seifertMatrixSignature A = 0 := fun {r A} hA => by
    have hdet := hA.natAbs_det_add_transpose_of_empty
    obtain ⟨F, ν, ⟨⟨g, hType⟩, hint, -, hν, hunit, ho⟩, x₀, a, b, hsm, hb, hS⟩ := hA
    have hL : L.carrier = ∅ := by simp [Link.carrier]
    have hint' : ∀ p ∈ F, IsSurfaceAt F p := fun p hp => hint p ⟨hp, hL ▸ notMem_empty p⟩
    have : ConnectedSpace F := hType.connectedSpace
    have : PathConnectedSpace F := pathConnectedSpace_of_surface (C := ∅)
      (fun p hp => hint' p hp.1) fun p hp => absurd hp (notMem_empty p)
    obtain ⟨Y, h1, h2⟩ := exists_projection_of_closed
      (isCompact_iff_compactSpace.2 hType.compactSpace) hint' hν hunit
      (fun γ w hγ hw => (ho γ w hγ hw).1) a hsm b hb hS
    have h := Matrix.signature_eq_of_block_projection A (0 : Matrix (Fin 0) (Fin 0) ℤ) 0
      (Matrix.fromBlocks Y 0 0 0) (by simp [Matrix.fromBlocks_multiply, h1])
      (by simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h2])
      (fun h0 => by simp [h0] at hdet) (by simp)
    exact h.trans (by
      simp [Matrix.signature, Matrix.posInertia, Matrix.negInertia, Matrix.charpoly])
  exact ⟨fun h => by
    obtain ⟨r, A, hA⟩ := h.1
    exact (h.2 r A hA).symm.trans (key hA), fun h => h ▸ ⟨⟨0, 0, isSeifertMatrix_of_empty L 0⟩,
      fun _ _ => key⟩⟩

end FurtherTheorems.GordonLitherland
