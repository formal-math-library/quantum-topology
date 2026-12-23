/-
The first two Reidemeister moves in the point model, stated for the cube of the smaller circles.
-/
import Canon.Lemmas.Khovanov.Odd.CurlCancellation

/-!
# The first two moves, with the face as a cube of circles

A face of a cube of circles is again a cube of circles on the same points, with the restricted
circle maps, marked points and signs.  The cancellations at a curl and at a bigon are restated
with this cube on the right, in its own height and quantum degree.

## Main results

* `KhovanovOdd.IsPointCube.restrict`, `KhovanovOdd.IsOddSign.restrict`: the restricted data.
* `KhovanovOdd.restrictFace_circleCube`: the face of the cube of one quantum degree is the cube
  of the restricted data with the degree moved by the height of the face.
* `KhovanovOdd.nonempty_homologyEquiv_circleCube_curl_merge`,
  `KhovanovOdd.nonempty_homologyEquiv_circleCube_curl_split`,
  `KhovanovOdd.nonempty_homologyEquiv_circleCube_bigon`: the moves.
-/

namespace KhovanovOdd

open ExteriorAlgebra KhovanovB Function

variable {R : Type*} [CommRing R] {X : Type*} [Fintype X] [DecidableEq X]
  {I I' : Type*} [DecidableEq I] [Fintype I] [DecidableEq I'] [Fintype I']
  {Circ : (I' → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]
  {circ : ∀ s, X → Circ s} {p q : I' → X} {ε : (I' → Bool) → I' → ℤˣ}

omit [Fintype X] [DecidableEq X] [Fintype I] [Fintype I'] [∀ s, DecidableEq (Circ s)]
  [∀ s, Fintype (Circ s)] in
/-- A face of a cube of circles is a cube of circles. -/
theorem IsPointCube.restrict (hP : IsPointCube circ p q) {f : I → I'}
    {ext : (I → Bool) → I' → Bool} (ext_apply : ∀ w c, ext w (f c) = w c)
    (ext_update : ∀ w c v, ext (update w c v) = update (ext w) (f c) v) :
    IsPointCube (Circ := fun w => Circ (ext w)) (fun w => circ (ext w)) (p ∘ f) (q ∘ f) := by
  intro w c hc
  show CubeCommutes.MergeOrSplit (circ (ext w)) (circ (ext (update w c true))) (p (f c)) (q (f c))
  rw [ext_update]
  exact hP (ext w) (f c) ((ext_apply w c).trans hc)

omit [Fintype X] [Fintype I] [Fintype I'] [∀ s, Fintype (Circ s)] in
/-- Signs that make every face anticommute restrict to a face. -/
theorem IsOddSign.restrict (hε : IsOddSign R circ p q ε) {f : I → I'} (hf : Injective f)
    {ext : (I → Bool) → I' → Bool} (ext_apply : ∀ w c, ext w (f c) = w c)
    (ext_update : ∀ w c v, ext (update w c v) = update (ext w) (f c) v) :
    IsOddSign R (Circ := fun w => Circ (ext w)) (fun w => circ (ext w)) (p ∘ f) (q ∘ f)
      fun w c => ε (ext w) (f c) := by
  intro w a b hab ha hb ω hω
  have h := hε (ext w) (f a) (f b) (fun h => hab (hf h)) ((ext_apply w a).trans ha)
    ((ext_apply w b).trans hb) ω hω
  simp only [← ext_update] at h
  exact h

/-- **A face as a cube of circles.**  The face of the cube of quantum degree `j` is the cube of
the restricted data of quantum degree `j - a`, when the face lies `a` higher. -/
theorem restrictFace_circleCube (hP : IsPointCube circ p q) (hsurj : ∀ s, Surjective (circ s))
    (hε : IsOddSign R circ p q ε) {f : I → I'} (hf : Injective f)
    {ext : (I → Bool) → I' → Bool} (ext_apply : ∀ w c, ext w (f c) = w c)
    (ext_update : ∀ w c v, ext (update w c v) = update (ext w) (f c) v) {a : ℤ}
    (hweight : ∀ w, ModCube.weight (ext w) = ModCube.weight w + a) (j : ℤ) :
    (circleCube hP hsurj hε j).restrictFace f hf ext ext_apply ext_update =
      circleCube (hP.restrict ext_apply ext_update) (fun w => hsurj (ext w))
        (hε.restrict hf ext_apply ext_update) (j - a) := by
  have hobj : (fun w => pointPiece R (circ (ext w)) (ModCube.weight (ext w)) j) =
      fun w => pointPiece R (circ (ext w)) (ModCube.weight w) (j - a) := by
    funext w
    refine le_antisymm (pointPiece_le le_rfl ?_) (pointPiece_le le_rfl ?_) <;>
      rw [hweight] <;> ring
  unfold ModCube.restrictFace circleCube
  simp only [ModCube.mk.injEq]
  exact ⟨hobj, rfl⟩

variable {X₀ : Type*} {Circ₀ : (I → Bool) → Type*} {circ₀ : ∀ s, X₀ → Circ₀ s} {p₀ q₀ : I → X₀}
  {f : I → I'} {κ : I'} {ext : Bool → (I → Bool) → I' → Bool} {φ : X₀ → X} {W : Set X} {Z : X}

/-- **A curl with the small circle at the resolution `0`.**  The homology of the large cube in
degree `i` and quantum degree `j` is that of the cube of the other layer in degree `i` and
quantum degree `j + 1`. -/
theorem nonempty_homologyEquiv_circleCube_curl_merge (hP : IsPointCube circ p q)
    (hsurj : ∀ s, Surjective (circ s)) (hε : IsOddSign R circ p q ε)
    (hC : CubeFace.IsCurl circ₀ p₀ q₀ circ p q f κ ext φ W Z false) (j i : ℤ) :
    Nonempty ((circleCube hP hsurj hε j).Homology i ≃ₗ[R]
      (circleCube (hP.restrict (hC.ext_j true) fun t c v => hC.ext_update true t c v)
        (fun w => hsurj (ext true w))
        (hε.restrict hC.face.inj (hC.ext_j true) fun t c v => hC.ext_update true t c v)
        (j + 1)).Homology i) := by
  have h := nonempty_homologyEquiv_curl_merge hP hsurj hε hC j i
  rwa [restrictFace_circleCube hP hsurj hε hC.face.inj (hC.ext_j true)
    (fun t c v => hC.ext_update true t c v) (a := 1) (fun w => by rw [curl_weight hC]; simp),
    show j + 2 - 1 = j + 1 by ring] at h

/-- **A curl with the small circle at the resolution `1`.**  The homology of the large cube in
degree `i + 1` and quantum degree `j` is that of the cube of the other layer in degree `i` and
quantum degree `j - 2`. -/
theorem nonempty_homologyEquiv_circleCube_curl_split (hP : IsPointCube circ p q)
    (hsurj : ∀ s, Surjective (circ s)) (hε : IsOddSign R circ p q ε)
    (hC : CubeFace.IsCurl circ₀ p₀ q₀ circ p q f κ ext φ W Z true) (j i : ℤ) :
    Nonempty ((circleCube hP hsurj hε j).Homology (i + 1) ≃ₗ[R]
      (circleCube (hP.restrict (hC.ext_j false) fun t c v => hC.ext_update false t c v)
        (fun w => hsurj (ext false w))
        (hε.restrict hC.face.inj (hC.ext_j false) fun t c v => hC.ext_update false t c v)
        (j - 2)).Homology i) := by
  have h := nonempty_homologyEquiv_curl_split hP hsurj hε hC j i
  rwa [restrictFace_circleCube hP hsurj hε hC.face.inj (hC.ext_j false)
    (fun t c v => hC.ext_update false t c v) (a := 0) (fun w => by rw [curl_weight hC]; simp),
    show j - 2 - 0 = j - 2 by ring] at h

/-- **A bigon.**  The homology of the large cube in degree `i + 1` and quantum degree `j` is that
of the cube of its kept face in degree `i` and quantum degree `j - 1`. -/
theorem nonempty_homologyEquiv_circleCube_bigon {a b : I'} {A B : X} (hP : IsPointCube circ p q)
    (hsurj : ∀ s, Surjective (circ s)) (hε : IsOddSign R circ p q ε)
    (hB : ReidemeisterII.IsBigon circ p q a b W A B) {f : I → I'} (hf : Injective f)
    {ext : (I → Bool) → I' → Bool} (ext_apply : ∀ w c, ext w (f c) = w c)
    (ext_update : ∀ w c v, ext (update w c v) = update (ext w) (f c) v)
    (hfa : ∀ t, ext t a = false) (hfb : ∀ t, ext t b = true)
    (hcases : ∀ c', c' = a ∨ c' = b ∨ ∃ c, f c = c') (j i : ℤ) :
    Nonempty ((circleCube hP hsurj hε j).Homology (i + 1) ≃ₗ[R]
      (circleCube (hP.restrict ext_apply ext_update) (fun w => hsurj (ext w))
        (hε.restrict hf ext_apply ext_update) (j - 1)).Homology i) := by
  have hweight : ∀ w, ModCube.weight (ext w) = ModCube.weight w + 1 := by
    intro w
    have hfb' : ∀ c, f c ≠ b := fun c h => by
      have := ext_apply (fun _ => false) c
      rw [h, hfb] at this
      exact Bool.noConfusion this
    have e : (Finset.univ.filter fun c => ext w c = true) =
        insert b ((Finset.univ.filter fun c => w c = true).image f) := by
      ext c
      rcases hcases c with rfl | rfl | ⟨c₀, rfl⟩
      · have hfa' : ∀ c₀, f c₀ ≠ c := fun c₀ h => by
          have := ext_apply (fun _ => true) c₀
          rw [h, hfa] at this
          exact Bool.noConfusion this
        simp [hfa, hfa', hB.ne]
      · simp [hfb]
      · simp [ext_apply, hfb', hf.eq_iff]
    rw [ModCube.weight, ModCube.weight, e, Finset.card_insert_of_notMem (by simp [hfb']),
      Finset.card_image_of_injective _ hf]
    push_cast
    rfl
  have h := nonempty_homologyEquiv_bigon hP hsurj hε hB f hf ext ext_apply ext_update hfa hfb
    hcases j i
  rwa [restrictFace_circleCube hP hsurj hε hf ext_apply ext_update hweight j] at h

end KhovanovOdd
